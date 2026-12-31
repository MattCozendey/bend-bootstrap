# Link: a function that starts itself again
# =========================================
#
# The code of a self jump puts the new words in the first locals (push, then set) and goes back
# to the start of the loop. jump: Ins.jump does what Native says, wherever the jumps go.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ../../../../Program/impl.bend as Pg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_exp.bend as Se
import ./sim_read.bend as Sr
import ./codes.bend as Cd
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./ins_exps.bend as Ie
import ./called.bend as Cl
import ./ins_call.bend as Ic
import ./ins_ret.bend as Ir
import ./ins_fn.bend as Fn
import ./ins_jump.bend as Ij
import ./ins_start.bend as St
import ./bodies.bend as Bo
import ./locals.bend as Lc
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Shared/proofs/nums.bend as Nms

# The new words
# -------------

# the two halves of a word
type Half is Data:
  Half{hi: U32, lo: U32}

def Halfs() -> Data:
  List<&2, Half>

def Row(+n: Nu.Nums, us: Sa.Wds(), hs: Halfs()) -> Data:
  match us hs:
    case Nil{} Nil{}:
      Unit
    case Con{+w, rest} Con{Half{+hi, +lo}, hr}:
      K.P2(Re.Is(n, w, hi, lo), Row(n, rest, hr))
    case _ _:
      {False{} == True{} : Bool}

def row.len(us: Sa.Wds(), hs: Halfs(), -n: Nu.Nums, h: Row(n, us, hs)) -> {Sa.Len(us) == List.length(&2, Half, hs) : Nat}:
  match us hs:
    case Nil{} Nil{}:
      {==}
    case Con{+w, +rest} Con{Half{+hi, +lo}, +hr}:
      (_, b) = h
      Equal.cong(Nat, Nat, k => 1n+k, Sa.Len(rest), List.length(&2, Half, hr), row.len(rest, hr, n, b))
    case Nil{} Con{+x, +hr}:
      K.ff({0n == List.length(&2, Half, Con{x, hr}) : Nat}, h)
    case Con{+w, +rest} Nil{}:
      K.ff({Sa.Len(Con{w, rest}) == 0n : Nat}, h)

# the stack st with a word, unless the word is in its local
def Top(is_old: Bool, hi: U32, lo: U32, st: Pc.Els()) -> Pc.Els():
  match is_old:
    case True{}:
      st
    case False{}:
      Con{Fg.El.w{hi, lo}, st}

def Tops(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, st: Pc.Els()) -> Pc.Els():
  match es hs:
    case Con{e, er} Con{Half{hi, lo}, hr}:
      Tops(er, hr, 1n+i, Top(Em.Loc.is(e, i), hi, lo, st))
    case _ _:
      st

def Old(is_old: Bool, +i: Nat, +hi: U32, +lo: U32, +ls: Pc.Values()) -> Data:
  match is_old:
    case True{}:
      Sa.At(ls, i, Ps.Value(hi, lo))
    case False{}:
      Unit

def Olds(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, +ls: Pc.Values()) -> Data:
  match es hs:
    case Con{e, er} Con{Half{hi, lo}, hr}:
      K.P2(Old(Em.Loc.is(e, i), i, hi, lo, ls), Olds(er, hr, 1n+i, ls))
    case _ _:
      Unit

# Push
# ----

def One(b: Bool, +e: Nt.Exp, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Re.Is(Pc.Pl.n(p), w, hi, lo), K.P2(Old(b, i, hi, lo, Pc.Pl.ls(p)), Pc.Runs(p, Em.New.push(b, e, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, Top(b, hi, lo, st))))>>

def one.old(+e: Nt.Exp, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, q: Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(Pc.Pl.ls(p), i, Ps.Value(hi, lo)), Re.Is(Pc.Pl.n(p), w, hi, lo))>>) -> One(True{}, e, i, p, hp, ps, st, h, l, w):
  (+hi, q1) = q
  (+lo, q2) = q1
  (a, r) = q2
  (hi, (lo, (r, (a, Pc.none(p, ps, st, h, l)))))

def one.new(+e: Nt.Exp, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, q: Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w)) -> One(False{}, e, i, p, hp, ps, st, h, l, w):
  (+hi, q1) = q
  (+lo, q2) = q1
  (r, to) = q2
  (hi, (lo, (r, (Unit{}, to))))

def one(b: Bool, +e: Nt.Exp, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +eb: {Em.Loc.is(e, i) == b : Bool}, +a: Sa.Locs(ws, Pc.Pl.ls(p), Pc.Pl.n(p)), +ew: {Nt.Exp.run(e, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>},
  g: Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, st, w)) -> One(b, e, i, p, hp, ps, st, h, l, w):
  match b:
    case True{}:
      one.old(e, i, p, hp, ps, st, h, l, w, Sa.locs.get(ws, Pc.Pl.ls(p), i, Pc.Pl.n(p), w, a, (%Cd.loc.is(e, i, eb) : {Nt.Exp.run(_, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>}; ew : {Nt.Exp.run(Nt.Exp.loc{i}, ws, m, gs, pages) == Some{w} : Maybe<&2, Nt.Wd>})))
    case False{}:
      one.new(e, i, p, hp, ps, st, h, l, w, g)

def Pushed(+es: List<&2, Nt.Exp>, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds()) -> Data:
  Sigma<&2, &2, Halfs(), hs => K.P2(Row(Pc.Pl.n(p), us, hs), K.P2(Olds(es, hs, i, Pc.Pl.ls(p)), Pc.Runs(p, Em.News.push(es, i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, Tops(es, hs, i, st))))>

def push.last(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +vs: Sa.Wds(), +hi: U32, +lo: U32, +h2: U32, +l2: U32, r: Re.Is(Pc.Pl.n(p), w, hi, lo), a: Old(Em.Loc.is(e, i), i, hi, lo, Pc.Pl.ls(p)), to: Pc.To(p, Em.New.push(Em.Loc.is(e, i), e, Em.At{Pc.Pl.t(p), hp}, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), Top(Em.Loc.is(e, i), hi, lo, st), h2, l2), q: Pushed(er, 1n+i, p, hp, ps, Top(Em.Loc.is(e, i), hi, lo, st), h2, l2, vs)) -> Pushed(Con{e, er}, i, p, hp, ps, st, h, l, Con{w, vs}):
  (+hs, q1) = q
  (row, q2) = q1
  (olds, runs) = q2
  (Con{Half{hi, lo}, hs}, ((r, row), ((a, olds), Pc.then.of(p, Em.News.push(Con{e, er}, i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), Top(Em.Loc.is(e, i), hi, lo, st), h2, l2, ps, Tops(er, hs, 1n+i, Top(Em.Loc.is(e, i), hi, lo, st)), to, runs))))

def push.then(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +vs: Sa.Wds(), g: One(Em.Loc.is(e, i), e, i, p, hp, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w), ih: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Pushed(er, 1n+i, p, hp, ps, st2, h2, l2, vs)) -> Pushed(Con{e, er}, i, p, hp, ps, st, h, l, Con{w, vs}):
  (+hi, g1) = g
  (+lo, g2) = g1
  (r, g3) = g2
  (a, g4) = g3
  (+h2, g5) = g4
  (+l2, to) = g5
  push.last(e, er, i, p, hp, ps, st, h, l, w, vs, hi, lo, h2, l2, r, a, to, ih(Top(Em.Loc.is(e, i), hi, lo, st), h2, l2))

def push.con(+e: Nt.Exp, +er: List<&2, Nt.Exp>, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, g: @+w: Nt.Wd -> @+ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> One(Em.Loc.is(e, i), e, i, p, hp, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w),
  ih: @+vs: Sa.Wds() -> @ev: {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Pushed(er, 1n+i, p, hp, ps, st2, h2, l2, vs)) -> Pushed(Con{e, er}, i, p, hp, ps, st, h, l, us):
  (+w, q1) = q
  (+vs, q2) = q1
  (+a, q3) = q2
  (b, c) = q3
  %c : Pushed(Con{e, er}, i, p, hp, ps, st, h, l, _)
  push.then(e, er, i, p, hp, ps, st, h, l, w, vs, g(w, a), ih(vs, b))

# the words of es that are not in their locals are on the stack
def push(es: List<&2, Nt.Exp>, +i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +a: Sa.Locs(ws, Pc.Pl.ls(p), Pc.Pl.n(p)), +s: Sa.Sees(p, hp, ws, m, gs, pages), +g: Wl.Exps.labs(es, Pc.Pl.n(p)), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool},
  +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Pushed(es, i, p, hp, ps, st, h, l, us):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), Nil{}, us, eu) : Pushed(Nil{}, i, p, hp, ps, st, h, l, _)
      (Nil{}, (Unit{}, (Unit{}, Pc.none(p, ps, st, h, l))))
    case Con{+e, +er}:
      push.con(e, er, i, p, hp, ps, st, h, l, us, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), Ie.cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(er, ws, m, gs, pages), us, eu),
        w => ew => one(Em.Loc.is(e, i), e, i, p, hp, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w, ws, m, gs, pages, {==}, a, ew, Se.exp(e, p, Em.News.push(er, 1n+i, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w, r, md, hp, ws, m, gs, pages, few, s, K.p2.fst(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(er, Pc.Pl.n(p)), g), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(er, Sa.Len(ws)), v), ew)),
        vs => ev => st2 => h2 => l2 => push(er, 1n+i, p, hp, ps, st2, h2, l2, vs, r, md, ws, m, gs, pages, few, a, s, K.p2.snd(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(er, Pc.Pl.n(p)), g), K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(er, Sa.Len(ws)), v), ev))

# Set
# ---

def Put(is_old: Bool, i: Nat, hi: U32, lo: U32, ls: Pc.Values()) -> Pc.Values():
  match is_old:
    case True{}:
      ls
    case False{}:
      List.set(&2, Sx.Wasm.Value, ls, i, Ps.Value(hi, lo))

# the locals after it
def Puts(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, ls: Pc.Values()) -> Pc.Values():
  match es hs:
    case Con{e, er} Con{Half{hi, lo}, hr}:
      Put(Em.Loc.is(e, i), i, hi, lo, Puts(er, hr, 1n+i, ls))
    case _ _:
      ls

# the local i is before the local t
def before(+x: Nat, +i: Nat, +t: Nat, h: {Nat.is_le(Nat.add(1n+x, i), t) == True{} : Bool}) -> {Nat.is_lt(i, t) == True{} : Bool}:
  K.le.lt(i, t, K.le.trans(1n+i, Nat.add(1n+x, i), t, (%K.add.comm(i, x) : {Nat.is_le(1n+i, 1n+_) == True{} : Bool}; K.le.both(i, Nat.add(i, x), K.le.add(i, x)) : {Nat.is_le(1n+i, 1n+Nat.add(x, i)) == True{} : Bool}), h))

def next(+x: Nat, +i: Nat, +t: Nat, h: {Nat.is_le(Nat.add(1n+x, i), t) == True{} : Bool}) -> {Nat.is_le(Nat.add(x, 1n+i), t) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(x, 1n+i), 1n+Nat.add(x, i), K.add.succ(x, i)) : {Nat.is_le(_, t) == True{} : Bool}
  h

def not.back(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case +a0 0n:
      K.lt.zero({Nat.is_eq(0n, a0) == False{} : Bool}, a0, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      not.back(p, q, h)

def set.one(b: Bool, +i: Nat, +hi: U32, +lo: U32, +fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +s: Ex.Wasm.Store, +ps: Pc.Is(), +st: Pc.Els(), +lt: {Nat.is_lt(i, U32.to_nat(t)) == True{} : Bool}) ->
  Mo.Goes(fx, Mo.Pos(e, n, Em.New.set(b, i, ps), Top(b, hi, lo, st), base, ls, t, h, l, s), Mo.Pos(e, n, ps, st, base, Put(b, i, hi, lo, ls), t, h, l, s), Em.New.set(b, i, ps), ps, n, z):
  match b:
    case True{}:
      R.here(fx, Mo.Pos(e, n, ps, st, base, ls, t, h, l, s), Mo.Cost(ps, n, z))
    case False{}:
      Mo.set(fx, e, n, z, base, ls, t, h, l, s, i, hi, lo, ps, st, N.fits.le(Nms.n32(), i, U32.to_nat(t), K.lt.weak(i, U32.to_nat(t), lt), Dou.fits.u32(t)), not.back(i, U32.to_nat(t), lt))

def set(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, +fx: Ex.Wasm.Fixed, +e: S.Env, +n: Nu.Nums, +z: Nat, +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +h: U32, +l: U32, +s: Ex.Wasm.Store, +ps: Pc.Is(), +st: Pc.Els(), +el: {List.length(&2, Nt.Exp, es) == List.length(&2, Half, hs) : Nat}, +le: {Nat.is_le(Nat.add(List.length(&2, Nt.Exp, es), i), U32.to_nat(t)) == True{} : Bool}) ->
  Mo.Goes(fx, Mo.Pos(e, n, Em.News.set(es, i, ps), Tops(es, hs, i, st), base, ls, t, h, l, s), Mo.Pos(e, n, ps, st, base, Puts(es, hs, i, ls), t, h, l, s), Em.News.set(es, i, ps), ps, n, z):
  match es hs:
    case Nil{} Nil{}:
      R.here(fx, Mo.Pos(e, n, ps, st, base, ls, t, h, l, s), Mo.Cost(ps, n, z))
    case Con{+x, +er} Con{Half{+hi, +lo}, +hr}:
      +b = Em.Loc.is(x, i)
      +p1 = {Em.New.set(b, i, ps) : Pc.Is()}
      +s1 = Top(b, hi, lo, st)
      +l1 = Puts(er, hr, 1n+i, ls)
      R.trans(fx, Mo.Pos(e, n, Em.News.set(er, 1n+i, p1), Tops(er, hr, 1n+i, s1), base, ls, t, h, l, s), Mo.Pos(e, n, p1, s1, base, l1, t, h, l, s), Mo.Pos(e, n, ps, st, base, Put(b, i, hi, lo, l1), t, h, l, s), Mo.Cost(Em.News.set(er, 1n+i, p1), n, z), Mo.Cost(p1, n, z), Mo.Cost(ps, n, z),
        set(er, hr, 1n+i, fx, e, n, z, base, ls, t, h, l, s, p1, s1, K.succ.inj(List.length(&2, Nt.Exp, er), List.length(&2, Half, hr), el), next(List.length(&2, Nt.Exp, er), i, U32.to_nat(t), le)),
        set.one(b, i, hi, lo, fx, e, n, z, base, l1, t, h, l, s, ps, st, before(List.length(&2, Nt.Exp, er), i, U32.to_nat(t), le)))
    case Nil{} Con{+y, +hr}:
      K.zero.succ(Mo.Goes(fx, Mo.Pos(e, n, ps, st, base, ls, t, h, l, s), Mo.Pos(e, n, ps, st, base, ls, t, h, l, s), ps, ps, n, z), List.length(&2, Half, hr), el)
    case Con{+x, +er} Nil{}:
      K.zero.succ(Mo.Goes(fx, Mo.Pos(e, n, Em.News.set(Con{x, er}, i, ps), st, base, ls, t, h, l, s), Mo.Pos(e, n, ps, st, base, ls, t, h, l, s), Em.News.set(Con{x, er}, i, ps), ps, n, z), List.length(&2, Nt.Exp, er), Equal.sym(Nat, 1n+List.length(&2, Nt.Exp, er), 0n, el))

# What is in the locals then
# --------------------------

def put.len(b: Bool, +i: Nat, +hi: U32, +lo: U32, +ls: Pc.Values()) -> {Sa.LenV(Put(b, i, hi, lo, ls)) == Sa.LenV(ls) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      I.set.len(Sx.Wasm.Value, ls, i, Ps.Value(hi, lo))

def puts.len(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, +ls: Pc.Values()) -> {Sa.LenV(Puts(es, hs, i, ls)) == Sa.LenV(ls) : Nat}:
  match es hs:
    case Con{+e, +er} Con{Half{+hi, +lo}, +hr}:
      Equal.trans(Nat, Sa.LenV(Put(Em.Loc.is(e, i), i, hi, lo, Puts(er, hr, 1n+i, ls))), Sa.LenV(Puts(er, hr, 1n+i, ls)), Sa.LenV(ls), put.len(Em.Loc.is(e, i), i, hi, lo, Puts(er, hr, 1n+i, ls)), puts.len(er, hr, 1n+i, ls))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

def put.low(b: Bool, +i: Nat, +hi: U32, +lo: U32, +ls: Pc.Values(), +j: Nat, +ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {List.get(&2, Sx.Wasm.Value, Put(b, i, hi, lo, ls), j) == List.get(&2, Sx.Wasm.Value, ls, j) : Maybe<&2, Sx.Wasm.Value>}:
  match b:
    case True{}:
      {==}
    case False{}:
      I.get.other(Sx.Wasm.Value, ls, i, j, Ps.Value(hi, lo), ne)

# those before the local i stay
def puts.low(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, +ls: Pc.Values(), +j: Nat, +lt: {Nat.is_lt(j, i) == True{} : Bool}) -> {List.get(&2, Sx.Wasm.Value, Puts(es, hs, i, ls), j) == List.get(&2, Sx.Wasm.Value, ls, j) : Maybe<&2, Sx.Wasm.Value>}:
  match es hs:
    case Con{+e, +er} Con{Half{+hi, +lo}, +hr}:
      Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, Put(Em.Loc.is(e, i), i, hi, lo, Puts(er, hr, 1n+i, ls)), j), List.get(&2, Sx.Wasm.Value, Puts(er, hr, 1n+i, ls), j), List.get(&2, Sx.Wasm.Value, ls, j), put.low(Em.Loc.is(e, i), i, hi, lo, Puts(er, hr, 1n+i, ls), j, not.back(j, i, lt)), puts.low(er, hr, 1n+i, ls, j, K.lt.succ(j, i, lt)))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

# from the local i on, there are the words
def Gets(hs: Halfs(), +i: Nat, +vs: Pc.Values()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Half{hi, lo}, hr}:
      K.P2(Sa.At(vs, i, Ps.Value(hi, lo)), Gets(hr, 1n+i, vs))

def gets.keep(hs: Halfs(), +k: Nat, b: Bool, +i: Nat, +hi: U32, +lo: U32, +vs: Pc.Values(), +lt: {Nat.is_lt(i, k) == True{} : Bool}, g: Gets(hs, k, vs)) -> Gets(hs, k, Put(b, i, hi, lo, vs)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Half{+hj, +lj}, +hr}:
      (a, r) = g
      +c = b
      (Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, Put(c, i, hi, lo, vs), k), List.get(&2, Sx.Wasm.Value, vs, k), Some{Ps.Value(hj, lj)}, put.low(c, i, hi, lo, vs, k, K.lt.ne(i, k, lt)), a), gets.keep(hr, 1n+k, c, i, hi, lo, vs, K.lt.succ(i, k, lt), r))

def get.one(b: Bool, +i: Nat, +hi: U32, +lo: U32, +ls: Pc.Values(), +vs: Pc.Values(), +same: {List.get(&2, Sx.Wasm.Value, vs, i) == List.get(&2, Sx.Wasm.Value, ls, i) : Maybe<&2, Sx.Wasm.Value>}, +lt: {Nat.is_lt(i, Sa.LenV(vs)) == True{} : Bool}, a: Old(b, i, hi, lo, ls)) -> Sa.At(Put(b, i, hi, lo, vs), i, Ps.Value(hi, lo)):
  match b:
    case True{}:
      Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, vs, i), List.get(&2, Sx.Wasm.Value, ls, i), Some{Ps.Value(hi, lo)}, same, a)
    case False{}:
      I.get.set(Sx.Wasm.Value, vs, i, Ps.Value(hi, lo), lt)

def puts.gets(es: List<&2, Nt.Exp>, hs: Halfs(), +i: Nat, +ls: Pc.Values(), +el: {List.length(&2, Nt.Exp, es) == List.length(&2, Half, hs) : Nat}, +le: {Nat.is_le(Nat.add(List.length(&2, Nt.Exp, es), i), Sa.LenV(ls)) == True{} : Bool}, a: Olds(es, hs, i, ls)) -> Gets(hs, i, Puts(es, hs, i, ls)):
  match es hs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+e, +er} Con{Half{+hi, +lo}, +hr}:
      (a1, a2) = a
      +vs = Puts(er, hr, 1n+i, ls)
      +b = Em.Loc.is(e, i)
      (get.one(b, i, hi, lo, ls, vs, puts.low(er, hr, 1n+i, ls, i, K.lt.next(i)), (%Equal.sym(Nat, Sa.LenV(vs), Sa.LenV(ls), puts.len(er, hr, 1n+i, ls)) : {Nat.is_lt(i, _) == True{} : Bool}; before(List.length(&2, Nt.Exp, er), i, Sa.LenV(ls), le) : {Nat.is_lt(i, Sa.LenV(vs)) == True{} : Bool}), a1),
        gets.keep(hr, 1n+i, b, i, hi, lo, vs, K.lt.next(i), puts.gets(er, hr, 1n+i, ls, K.succ.inj(List.length(&2, Nt.Exp, er), List.length(&2, Half, hr), el), next(List.length(&2, Nt.Exp, er), i, Sa.LenV(ls), le), a2)))
    case Nil{} Con{+y, +hr}:
      K.zero.succ(Gets(Con{y, hr}, i, ls), List.length(&2, Half, hr), el)
    case Con{+x, +er} Nil{}:
      Unit{}

def drop.get(vs: Pc.Values(), i: Nat, +v: Sx.Wasm.Value, e: Sa.At(vs, i, v)) -> {List.drop(&2, Sx.Wasm.Value, vs, i) == Con{v, List.drop(&2, Sx.Wasm.Value, vs, 1n+i)} : Pc.Values()}:
  match vs i:
    case Nil{} +i0:
      K.none.some(Sx.Wasm.Value, {List.drop(&2, Sx.Wasm.Value, Nil{}, i0) == Con{v, List.drop(&2, Sx.Wasm.Value, Nil{}, 1n+i0)} : Pc.Values()}, v, e)
    case Con{+x, +rest} 0n:
      %Equal.sym(Pc.Values(), List.drop(&2, Sx.Wasm.Value, rest, 0n), rest, K.drop.zero(Sx.Wasm.Value, rest)) : {Con{x, rest} == Con{v, _} : Pc.Values()}
      Equal.cong(Sx.Wasm.Value, Pc.Values(), y => Con{y, rest}, x, v, K.some.inj(Sx.Wasm.Value, x, v, e))
    case Con{_, +rest} 1n++j:
      drop.get(rest, j, v, e)

def locs(us: Sa.Wds(), hs: Halfs(), +i: Nat, +vs: Pc.Values(), +n: Nu.Nums, r: Row(n, us, hs), g: Gets(hs, i, vs)) -> Sa.Locs(us, List.drop(&2, Sx.Wasm.Value, vs, i), n):
  match us hs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+w, +rest} Con{Half{+hi, +lo}, +hr}:
      (r1, r2) = r
      (g1, g2) = g
      %Equal.sym(Pc.Values(), List.drop(&2, Sx.Wasm.Value, vs, i), Con{Ps.Value(hi, lo), List.drop(&2, Sx.Wasm.Value, vs, 1n+i)}, drop.get(vs, i, Ps.Value(hi, lo), g1)) : Sa.Locs(Con{w, rest}, _, n)
      ((hi, (lo, ({==}, r1))), locs(rest, hr, 1n+i, vs, n, r2, g2))
    case Nil{} Con{+x, +hr}:
      Unit{}
    case Con{+w, +rest} Nil{}:
      K.ff(Sa.Locs(Con{w, rest}, List.drop(&2, Sx.Wasm.Value, vs, i), n), r)
# The jump
# --------

# what each function that is a loop does from its start again, when a run with the fuel p goes
# there
def Rounds(-p: Nat, -fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>) -> Kind(&1):
  @+f: Nt.Fn -> @+k: Nat -> @+c: Nt.Ins -> @+us: Sa.Wds() -> @+ls: Pc.Values() -> @+h: U32 -> @+l: U32 -> @+m: Sa.Wds() -> @+gs: Sa.Wds() -> @+pages: Nat -> @+max: Nat -> @+oks: List<&2, Bool> -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+fr: Do.Frames() -> @+cs: Do.Asks() ->
    @+ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>} -> @+eb: {Bo.IsLoop(f, k, c) == True{} : Bool} -> @+here: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds) -> @+a: Sa.Locs(us, ls, n) -> @+el: {Sa.Len(us) == k : Nat} -> @+r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, k, 0n))), Sa.LenV(ls)) == True{} : Bool} -> @+gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}) -> @+dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, fr)), Pg.Program.frames()) == True{} : Bool} ->
    En.Code(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), p, fx, o, n, Wl.Most(p, fs, n), [St.Lab(f, k, c, n)], fr, cs, Nil{}, ls, U32.from_nat(Lc.Last(c, k, 0n)), gl, mem, h, l, pages, oks, St.Own(c, k, Em.Self.loop{f, k, 0n}))

# one round costs less than a call
def round.le(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +n: Nu.Nums, +y: Nat, +z: Nat, +j: Nat, +eb: {Bo.IsLoop(f, k, c) == True{} : Bool}, le: {Nat.is_le(Co.Cost(Wl.Code(Nt.Fun{f, k, c}, n), y), z) == True{} : Bool}) -> {Nat.is_le(1n+Mo.Cost(St.Own(c, k, Em.Self.loop{f, k, 0n}), n, y), Nat.add(z, Nat.add(j, 1n))) == True{} : Bool}:
  +r = Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}})
  +q = Mo.Cost(St.Own(c, k, Em.Self.loop{f, k, 0n}), n, y)
  +e = {(%eb : {Em.Fun.put(Nt.Fun{f, k, c}) == Bo.Shape(_, r, f, k, U32.from_nat(k), c) : Em.Body}; Bo.shape(f, k, c) : {Em.Fun.put(Nt.Fun{f, k, c}) == Bo.Shape(True{}, r, f, k, U32.from_nat(k), c) : Em.Body}) : {Em.Fun.put(Nt.Fun{f, k, c}) == Bo.Shape(True{}, r, f, k, U32.from_nat(k), c) : Em.Body}}
  K.le.trans(1n+q, z, Nat.add(z, Nat.add(j, 1n)), K.le.trans(1n+q, 1n+Nat.add(q, 1n), z, K.le.add(q, 1n), (%e : {Nat.is_le(Co.Cost(Lo.Low.code(Bo.Body.xs(_), n), y), z) == True{} : Bool}; le : {Nat.is_le(1n+Nat.add(q, 1n), z) == True{} : Bool})), K.le.add(z, Nat.add(j, 1n)))

# the words are in their locals: back to the start
def self.set(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +d: Nat, +us: Sa.Wds(), +ls2: Pc.Values(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, +eb: {Bo.IsLoop(f, k, c) == True{} : Bool}, +fd: {N.fits(Nms.n32(), d) == True{} : Bool}, +ld: {List.drop(&2, Ex.Wasm.Label, bs, d) == [St.Lab(f, k, c, n)] : En.Labels()}, +et: {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}, +here: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds), +el: {Sa.Len(us) == k : Nat}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +as: Sa.Locs(us, ls2, n), +r: {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls2)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}, Nil{}, base, ls2, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)))) -> Do.Does(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, c0, a, o, n, callers, cs):
  +t2 = U32.from_nat(Lc.Last(c, k, 0n))
  +own = St.Own(c, k, Em.Self.loop{f, k, 0n})
  +c2 = Mo.Pos(S.Env{[St.Lab(f, k, c, n)], 1n, callers, cs}, n, own, Nil{}, Nil{}, ls2, t, h, l, Ms.St(o, gl, pages, mem, oks))
  Cl.tail(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), p, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}, Nil{}, base, ls2, t, h, l, Ms.St(o, gl, pages, mem, oks)), c2, a, Nat.add(z, Nat.add(En.Depth(bs), 1n)), 1n+Mo.Cost(own, n, Wl.Most(p, fs, n)), o, n, callers, cs, pre,
    S.br(fx, bs, U32.from_nat(d), C.As.code(Lo.Low.code(own, n), Nil{}), Nil{}, base, Fg.put(ls2, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks), callers, cs, (%Equal.sym(Nat, U32.to_nat(U32.from_nat(d)), d, U321.to.from(d, fd)) : {List.drop(&2, Ex.Wasm.Label, bs, _) == [St.Lab(f, k, c, n)] : En.Labels()}; ld : {List.drop(&2, Ex.Wasm.Label, bs, U32.to_nat(U32.from_nat(d))) == [St.Lab(f, k, c, n)] : En.Labels()})),
    round.le(f, k, c, n, Wl.Most(p, fs, n), z, En.Depth(bs), eb, lz(f, Nt.Fun{f, k, c}, ef)),
    (%Equal.sym(U32, t, t2, et) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), p, fx, Mo.Pos(S.Env{[St.Lab(f, k, c, n)], 1n, callers, cs}, n, own, Nil{}, Nil{}, ls2, _, h, l, Ms.St(o, gl, pages, mem, oks)), 1n+Mo.Cost(own, n, Wl.Most(p, fs, n)), o, n, callers, cs);
     rounds(f, k, c, us, ls2, h, l, m, gs, pages, max, oks, gl, mem, callers, cs, ef, eb, here, as, el, (%et : {Nat.is_lt(1n+U32.to_nat(_), Sa.LenV(ls2)) == True{} : Bool}; r : {Nat.is_lt(1n+U32.to_nat(t2), Sa.LenV(ls2)) == True{} : Bool}), gb, dep)
     : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), p, fx, c2, 1n+Mo.Cost(own, n, Wl.Most(p, fs, n)), o, n, callers, cs)))

def self.pushed(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +d: Nat, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +c0: R.Cfg, +a: Nat, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, +eb: {Bo.IsLoop(f, k, c) == True{} : Bool}, +fd: {N.fits(Nms.n32(), d) == True{} : Bool}, +ld: {List.drop(&2, Ex.Wasm.Label, bs, d) == [St.Lab(f, k, c, n)] : En.Labels()}, +et: {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}, +here: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds), +el: {Sa.Len(us) == k : Nat}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +en: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_le(Sa.Len(us), U32.to_nat(t)) == True{} : Bool}, +r: {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m, gs, pages, max, oks}), +pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), a, Nat.add(En.Depth(bs), Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z))), q: Pushed(es, 0n, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}), Nil{}, h, l, us)) -> Do.Does(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, c0, a, o, n, callers, cs):
  (+hs, q1) = q
  (+row, q2) = q1
  (+olds, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +eh = {Equal.trans(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), List.length(&2, Half, hs), en, row.len(us, hs, n, row)) : {List.length(&2, Nt.Exp, es) == List.length(&2, Half, hs) : Nat}}
  +le = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Exp, es), 0n), List.length(&2, Nt.Exp, es), K.add.zero(List.length(&2, Nt.Exp, es))) : {Nat.is_le(_, U32.to_nat(t)) == True{} : Bool}; %Equal.sym(Nat, List.length(&2, Nt.Exp, es), Sa.Len(us), en) : {Nat.is_le(_, U32.to_nat(t)) == True{} : Bool}; lt : {Nat.is_le(Nat.add(List.length(&2, Nt.Exp, es), 0n), U32.to_nat(t)) == True{} : Bool}) : {Nat.is_le(Nat.add(List.length(&2, Nt.Exp, es), 0n), U32.to_nat(t)) == True{} : Bool}}
  +ls2 = Puts(es, hs, 0n, ls)
  +x0 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
  +x1 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}), Tops(es, hs, 0n, Nil{}), base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks))
  +x2 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}, Nil{}, base, ls2, t, h2, l2, Ms.St(o, gl, pages, mem, oks))
  self.set(f, k, c, d, us, ls2, p, fx, o, n, z, bs, callers, cs, base, t, gl, mem, h2, l2, m, gs, pages, max, oks, fs, ds, c0, a, ef, eb, fd, ld, et, here, el, dep, lz, rounds,
    (%K.drop.zero(Sx.Wasm.Value, ls2) : Sa.Locs(us, _, n); locs(us, hs, 0n, ls2, n, row, puts.gets(es, hs, 0n, ls, eh, K.le.trans(Nat.add(List.length(&2, Nt.Exp, es), 0n), U32.to_nat(t), Sa.LenV(ls), le, K.lt.weak(U32.to_nat(t), Sa.LenV(ls), K.lt.pred(U32.to_nat(t), Sa.LenV(ls), r))), olds)) : Sa.Locs(us, ls2, n)),
    (%Equal.sym(Nat, Sa.LenV(ls2), Sa.LenV(ls), puts.len(es, hs, 0n, ls)) : {Nat.is_lt(1n+U32.to_nat(t), _) == True{} : Bool}; r : {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls2)) == True{} : Bool}), gb,
    R.trans(fx, c0, x0, x2, a, Nat.add(En.Depth(bs), Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n)), pre,
      (%Ij.end.le(En.Depth(bs), z) : R.Goes(fx, x0, x2, Nat.add(En.Depth(bs), Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z)), _);
       R.more(fx, x0, x2, Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z), 1n+Nat.add(z, 1n), En.Depth(bs), R.trans(fx, x0, x1, x2, Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z), Mo.Cost(Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}), n, z), 1n+Nat.add(z, 1n), to, set(es, hs, 0n, fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks), Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}, Nil{}, eh, le)))
       : R.Goes(fx, x0, x2, Nat.add(En.Depth(bs), Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z)), 1n+Nat.add(z, Nat.add(En.Depth(bs), 1n))))))

def self.saved(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +d: Nat, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, +eb: {Bo.IsLoop(f, k, c) == True{} : Bool}, +fd: {N.fits(Nms.n32(), d) == True{} : Bool}, +ld: {List.drop(&2, Ex.Wasm.Label, bs, d) == [St.Lab(f, k, c, n)] : En.Labels()}, +et: {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}, +here: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds), +el: {Sa.Len(us) == k : Nat}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lt: {Nat.is_le(Sa.Len(us), U32.to_nat(t)) == True{} : Bool}, r0: Ir.Saved(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})))) -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})))):
  (+gl2, r1) = r0
  (+h2, r2) = r1
  (+l2, r3) = r2
  (+lv2, r4) = r3
  (rg, to) = r4
  +sh = Li.shape(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2)
  +pl = {Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl2, pages, mem, oks} : Pc.Pl}
  self.pushed(f, k, c, d, us, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, m, gs, pages, max, oks, hp, fs, ds, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))), n, z)), ef, eb, fd, ld, et, here, el, dep, lz, rounds,
    Ie.runs.len(es, ws, m, gs, pages, us, eu), lt, Li.at.room(hp, t, ls, Li.shape.hp(hp, ws, ls, t, sh)), Ir.glob(fx, n, ls, t, gl2, mem, ws, m, gs, pages, max, oks, hp, lv2, rg),
    R.more(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))), Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), Nil{}, base, ls, t, h2, l2, Ms.St(o, gl2, pages, mem, oks)), Mo.Cost(Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))), n, z), Mo.Cost(Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), n, z), En.Depth(bs), to),
    push(es, 0n, pl, hp, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}), Nil{}, h2, l2, us, Li.ready(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), md, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.locs(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, lv2), Li.sees(fx, n, hp, ws, ls, t, gl2, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv2), g, v, eu))

# it has as many words as the function
def words.are(+n0: Nat, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +en: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +ek: {n0 == List.length(&2, Nt.Exp, es) : Nat}) -> {Sa.Len(us) == n0 : Nat}:
  Equal.sym(Nat, n0, Sa.Len(us), Equal.trans(Nat, n0, List.length(&2, Nt.Exp, es), Sa.Len(us), ek, en))

def few.words(+k: Nat, +c: Nt.Ins, +us: Sa.Wds(), +t: U32, +et: {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}, +el: {Sa.Len(us) == k : Nat}, +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+k)) == True{} : Bool}) -> {Nat.is_le(Sa.Len(us), U32.to_nat(t)) == True{} : Bool}:
  %Equal.sym(U32, t, U32.from_nat(Lc.Last(c, k, 0n)), et) : {Nat.is_le(Sa.Len(us), U32.to_nat(_)) == True{} : Bool}
  St.shape.few(Lc.Last(c, k, 0n), us, St.fits.last(c, k, fz), (%Equal.sym(Nat, Sa.Len(us), k, el) : {Nat.is_le(_, Lc.Last(c, k, 0n)) == True{} : Bool}; Lc.last.n(c, k, 0n) : {Nat.is_le(Sa.Len(us), Lc.Last(c, k, 0n)) == True{} : Bool}))

def here.fits(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds)) -> {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+k)) == True{} : Bool}:
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, h4) = h3
  (a, _) = h4
  a

def self.words(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +d: Nat, +us: Sa.Wds(), +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, +eb: {Bo.IsLoop(f, k, c) == True{} : Bool}, +fd: {N.fits(Nms.n32(), d) == True{} : Bool}, +ld: {List.drop(&2, Ex.Wasm.Label, bs, d) == [St.Lab(f, k, c, n)] : En.Labels()}, +et: {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}, +here: Wl.Here(Nt.Fun{f, k, c}, fx, o, n, fs, ds), +el: {Sa.Len(us) == k : Nat}, +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max)) -> En.Code(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Sa.Len(us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})))):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, ef) : En.Code(Nt.Res.code(Nt.Fun.code(_, Sa.Len(us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))))
  %Equal.sym(Nat, Sa.Len(us), k, el) : En.Code(Nt.Res.code(Nt.Fun.code.if(Nat.is_eq(k, _), c), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))))
  %Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)) : En.Code(Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs)), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}}))))
  self.saved(f, k, c, d, us, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, ef, eb, fd, ld, et, here, el, dep, lz, rounds, md, g, v, eu, few.words(k, c, us, t, et, el, here.fits(fx, o, n, fs, ds, f, k, c, here)), Ir.save(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})), lv))

# Ins.jump back to the loop. a: the words
def self(a: Maybe<&2, Sa.Wds()>, +f: Nt.Fn, +k: Nat, +d: Nat, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +ek: {k == List.length(&2, Nt.Exp, es) : Nat}, rd: St.Again(Em.Self.loop{f, k, d}, fs, n, bs, t)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})))):
  match a:
    case Some{+us}:
      (+c, r1) = rd
      (+ef, r2) = r1
      (+eb, r3) = r2
      (+fd, r4) = r3
      (+ld, et) = r4
      self.words(f, k, c, d, us, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, ef, eb, fd, ld, et, Fn.named(f, k, c, fx, o, n, fs, ds, f, Wl.find(fs, f, Nt.Fun{f, k, c}, fx, o, n, fs, ds, wo, ef)), words.are(k, us, es, Ie.runs.len(es, ws, m, gs, pages, us, ea), ek), dep, lz, rounds, md, g, v, ea, lv)
    case None{}:
      Unit{}

def jump.is(+a: Maybe<&2, Sa.Wds()>, +f2: Nt.Fn, +k: Nat, +d: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +e: {Em.Self.is(f2, k, f, List.length(&2, Nt.Exp, es)) == True{} : Bool}, +rd: St.Again(Em.Self.loop{f2, k, d}, fs, n, bs, t)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.News.push(es, 0n, Em.At{t, hp}, Em.News.set(es, 0n, Con{Em.Instr.br{U32.from_nat(d)}, Nil{}})))):
  self(a, f, k, d, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, wo, md, g, v, ea, lv, dep, lz, rounds, K.eq.nat(k, List.length(&2, Nt.Exp, es), K.and.l(Nat.is_eq(k, List.length(&2, Nt.Exp, es)), Nt.Fn.is_eq(f2, f), e)),
    (%{Sam.fn.eq(f2, f, K.and.r(Nat.is_eq(k, List.length(&2, Nt.Exp, es)), Nt.Fn.is_eq(f2, f), e)) : {f2 == f : Nt.Fn}} : St.Again(Em.Self.loop{_, k, d}, fs, n, bs, t); rd : St.Again(Em.Self.loop{f, k, d}, fs, n, bs, t)))

def jump.if(b: Bool, +a: Maybe<&2, Sa.Wds()>, +f2: Nt.Fn, +k: Nat, +d: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +e: {Em.Self.is(f2, k, f, List.length(&2, Nt.Exp, es)) == b : Bool}, +rd: St.Again(Em.Self.loop{f2, k, d}, fs, n, bs, t)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Jump.if(b, f, es, d, Em.At{t, hp}))):
  match b:
    case True{}:
      jump.is(a, f2, k, d, f, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, wo, md, g, v, ea, lv, dep, lz, rounds, e, rd)
    case False{}:
      Ij.jump(a, f, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, calls, wo, md, g, v, ea, lv, dep, lz)

# Ins.jump, whose jumps to its own function go to me
def jump(me: Em.Self, +a: Maybe<&2, Sa.Wds()>, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(f, ds), 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), rounds: Rounds(p, fx, o, n, fs, ds), +rd: St.Again(me, fs, n, bs, t)) -> En.Code(Nt.Res.words(a, us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Hp.save(hp, Em.Jump.put(me, f, es, Em.At{t, hp}))):
  match me:
    case Em.Self.none{}:
      Ij.jump(a, f, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, calls, wo, md, g, v, ea, lv, dep, lz)
    case Em.Self.loop{+f2, +k, +d}:
      jump.if(Em.Self.is(f2, k, f, List.length(&2, Nt.Exp, es)), a, f2, k, d, f, es, p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, calls, wo, md, g, v, ea, lv, dep, lz, rounds, {==}, rd)

# In a block
# ----------

def in.if(b: Bool, +f: Nt.Fn, +k: Nat, +d: Nat, +fs: List<&2, Nt.Fun>, +n: Nu.Nums, +bs: En.Labels(), +t: U32, +x: Ex.Wasm.Label, +e: {Nat.is_lt(d, Nms.n100()) == b : Bool}, rd: St.Again(Em.Self.loop{f, k, d}, fs, n, bs, t)) -> St.Again(Em.Self.if(b, f, k, 1n+d), fs, n, Con{x, bs}, t):
  match b:
    case False{}:
      Unit{}
    case True{}:
      (+c, r1) = rd
      (ef, r2) = r1
      (eb, r3) = r2
      (_, r4) = r3
      (c, (ef, (eb, (N.fits.le(Nms.n32(), 1n+d, Nms.n100(), K.lt.le(d, Nms.n100(), e), {==}), r4))))

# inside a block more, there is one block more before it
def in(me: Em.Self, +fs: List<&2, Nt.Fun>, +n: Nu.Nums, +bs: En.Labels(), +t: U32, +x: Ex.Wasm.Label, rd: St.Again(me, fs, n, bs, t)) -> St.Again(Em.Self.in(me), fs, n, Con{x, bs}, t):
  match me:
    case Em.Self.none{}:
      Unit{}
    case Em.Self.loop{+f, +k, +d}:
      in.if(Nat.is_lt(d, Nms.n100()), f, k, d, fs, n, bs, t, x, {==}, rd)
