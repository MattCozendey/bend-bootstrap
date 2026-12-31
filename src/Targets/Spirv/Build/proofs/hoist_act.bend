# frames in time: the end of a block, and the step of each code
# ==============================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/impl.bend as Dr
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./hoist_step.bend as S
import ./hoist_both.bend as Hb
import ./hoist_early.bend as Ea

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def Frs() -> Data:
  List<&2, Fl.Frame>

def Vm() -> Data:
  Maybe<&2, Fl.Val>

def O(+st: Bls(), +ps: Pts()) -> Bls():
  S.O(st, ps)

def N(+st: Bls(), +ps: Pts(), +ch: Bool) -> Bls():
  S.N(st, ps, ch)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(+ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

def Sk(+ps: Pts(), +w: Nat, +fs: Frs(), +gs: Frs()) -> Data:
  S.Sk(ps, w, fs, gs)

def SR(+st: Bls(), +ps: Pts(), +w: Nat, a: Fl.Step, b: Fl.Step) -> Data:
  S.SR(st, ps, w, a, b)

# Frames under their own names
# ----------------------------

# go on with c under a frame
def under.none(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, ww, Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{C(c, t), e, Con{Fl.Frame{f, vs}, gs}}}):
  Inl{(h, (all, (t, (Con{Fl.Frame{f, vs}, gs}, ((gc, Inl{(gs, ({==}, sk))}), {==})))))}

# the value of a level under a frame of the runtime
def eval.next(+st: Bls(), +ps: Pts(), +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, gs}}}):
  under.none(st, ps, Nt.Home.rt{}, Nil{}, Sy.E(), Fl.Code.eval{Fl.Atom.loc{0n}}, e, f, vs, ww, fs, gs, sk, Inl{{==}})

# A value for a frame that waits under its new name
# -------------------------------------------------

def late(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +v: Fl.Val, +vs: Fl.Val, +xs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +x: {Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as) == Some{xs} : Vm()}, k: S.Alikes(v, Fl.Val.opq{}, vs, as)) ->
  S.Late(st, ps, 1n+ww, Fl.State{Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fs}, Fl.State{C(c, H.Home.hoists(all)), Fl.Val.con{v, vs}, Con{Fl.Frame{g, xs}, gs}}):
  (+r, k1) = k
  (e1, e2) = k1
  +e = {Fl.Val.con{v, vs} : Fl.Val}
  +q = {K.some.inj(Fl.Val, r, xs, Equal.trans(Vm(), Some{r}, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Some{xs}, Equal.sym(Vm(), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Some{r}, e2), x)) : {r == xs : Fl.Val}}
  (Fl.State{c, e, Con{Fl.Frame{g, xs}, fs}}, (ww,
    ((%Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{xs}, (%q : {Fl.Atom.vals(e, as) == Some{_} : Vm()}; e1)) : {Fl.Step.with(_, z => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, z}, fs}}}) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, xs}, fs}}} : Fl.Step}; {==}),
    ({==}, (h, (all, (H.Home.hoists(all), (Con{Fl.Frame{g, xs}, gs}, ((Inr{((i, {==}), K.and.r(H.Push.is_framed(g, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(c, h, all), o))}, Inl{(gs, ({==}, sk))}), {==})))))))))

def ret.early.if(z: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +n: Nat, +v: Fl.Val, +vs: Fl.Val, +xs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +q: {Nat.is_eq(n, 1n+Fl.Val.length(vs)) == z : Bool}, +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +a: Tr(H.Atoms.are_early(as)), +b: Tr(H.Atoms.are_below(as, n)), +x: {Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as) == Some{xs} : Vm()}) ->
  SR(st, ps, 1n+ww, Fl.Step.start(z, Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fs), Fl.Step.start(z, C(c, H.Home.hoists(all)), Fl.Val.con{v, vs}, Con{Fl.Frame{g, xs}, gs})):
  match z:
    case False{}:
      Unit{}
    case True{}:
      Inr{late(st, ps, h, all, i, g, as, c, v, vs, xs, ww, fs, gs, sk, o, x, S.alikes(as, v, Fl.Val.opq{}, vs, a, (%K.eq.nat(n, 1n+Fl.Val.length(vs), q) : Tr(H.Atoms.are_below(as, _)); b)))}

# A home with an entry is small
# -----------------------------

def Few() -> Nat:
  U32.to_nat(1048576)

def low.lt(+u: Nat, +k: U32, l: Tr(Bool.and(Nt.Nat.fits(u), U32.is_lt(U32.from_nat(u), k)))) -> Tr(Nat.is_lt(u, U32.to_nat(k))):
  +l1 = l
  %K.eq.nat(U32.to_nat(U32.from_nat(u)), u, K.and.l(Nt.Nat.fits(u), U32.is_lt(U32.from_nat(u), k), l1)) : Tr(Nat.is_lt(_, U32.to_nat(k)))
  No.lt.nat(U32.from_nat(u), k, K.and.r(Nt.Nat.fits(u), U32.is_lt(U32.from_nat(u), k), l1))

def low.name(c: Fl.Block, +r: Bls(), l: Tr(Gb.Blocks.are_low(Con{c, r}))) -> K.P2(Tr(Bool.and(Nt.Nat.fits(Sl.Fn.num(Jb.Name.of(c))), U32.is_lt(U32.from_nat(Sl.Fn.num(Jb.Name.of(c))), 1048576))), Tr(Gb.Blocks.are_low(r))):
  match c:
    case Fl.Block{+f, +w, +n, +d}:
      +x = Bool.and(Nt.Nat.fits(Sl.Fn.num(f)), U32.is_lt(U32.from_nat(Sl.Fn.num(f)), 1048576))
      +l1 = {l : Tr(Bool.and(x, Gb.Blocks.are_low(r)))}
      (K.and.l(x, Gb.Blocks.are_low(r), l1), K.and.r(x, Gb.Blocks.are_low(r), l1))

def low.few(cs: Bls(), +h: Nt.Home, +i: Nat, +o: Tr(Fs.Blocks.are_of(cs, h, i)), +l: Tr(Gb.Blocks.are_low(cs)), +k: Tr(Nat.is_le(i, Few()))) -> Tr(Nat.is_le(Nat.add(i, List.length(&2, Fl.Block, cs)), Few())):
  match cs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Tr(Nat.is_le(_, Few()))
      k
    case Con{+c, +rest}:
      +m = List.length(&2, Fl.Block, rest)
      +x = Bool.and(Nt.Nat.fits(Sl.Fn.num(Jb.Name.of(c))), U32.is_lt(U32.from_nat(Sl.Fn.num(Jb.Name.of(c))), 1048576))
      +n = {low.lt(Sl.Fn.num(Jb.Name.of(c)), 1048576, K.p2.fst(Tr(x), Tr(Gb.Blocks.are_low(rest)), low.name(c, rest, l))) : Tr(Nat.is_lt(Sl.Fn.num(Jb.Name.of(c)), Few()))}
      +e = {Equal.trans(Nat, Sl.Fn.num(Jb.Name.of(c)), Sl.Fn.num(Nt.Home.fn(h, i)), i, Equal.cong(Nt.Fn, Nat, y => Sl.Fn.num(y), Jb.Name.of(c), Nt.Home.fn(h, i), Jb.at.name(c, Nt.Home.fn(h, i), K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o))), Ta.num.fn(h, i)) : {Sl.Fn.num(Jb.Name.of(c)) == i : Nat}}
      %Equal.sym(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), K.add.succ(i, m)) : Tr(Nat.is_le(_, Few()))
      low.few(rest, h, 1n+i, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), K.p2.snd(Tr(x), Tr(Gb.Blocks.are_low(rest)), low.name(c, rest, l)), K.lt.le(i, Few(), (%e : Tr(Nat.is_lt(_, Few())); n)))

def few.if(low: Bool, +all: Bls(), +h: Nt.Home, +f: Nt.Fn, +y: Gb.Hoist, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +l: {Bool.and(Nat.is_lt(List.length(&2, Fl.Block, all), U32.to_nat(1048576)), Gb.Blocks.are_low(all)) == low : Bool}, q: {Gb.Hoists.get(Gb.Blocks.hoists.if(low, all), f) == Some{y} : Hm()}) -> Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())):
  match low:
    case False{}:
      K.none.some(Gb.Hoist, Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())), y, (%Sy.get.none(f) : {_ == Some{y} : Hm()}; q))
    case True{}:
      low.few(all, h, 0n, o, K.and.r(Nat.is_lt(List.length(&2, Fl.Block, all), U32.to_nat(1048576)), Gb.Blocks.are_low(all), l), K.le.of_zero(Few()))

def few.fit(fit: Bool, +t: Gb.Hoists(), +all: Bls(), +f: Nt.Fn, +y: Gb.Hoist, k: {Gb.Hoists.get(t, f) == Some{y} : Hm()} -> Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())), q: {Gb.Hoists.get(Gb.Hoists.if(fit, t), f) == Some{y} : Hm()}) -> Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())):
  match fit:
    case True{}:
      k(q)
    case False{}:
      K.none.some(Gb.Hoist, Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())), y, (%Sy.get.none(f) : {_ == Some{y} : Hm()}; q))

# LAW: the numbers of the new blocks start behind the others
def few(+all: Bls(), +h: Nt.Home, +f: Nt.Fn, +y: Gb.Hoist, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{y} : Hm()}) -> Tr(Nat.is_le(List.length(&2, Fl.Block, all), Few())):
  +low = Bool.and(Nat.is_lt(List.length(&2, Fl.Block, all), U32.to_nat(1048576)), Gb.Blocks.are_low(all))
  +t = Gb.Blocks.hoists.if(low, all)
  few.fit(Dr.Blocks.fit(Gb.Blocks.early(all, t)), t, all, f, y, e => few.if(low, all, h, f, y, o, {==}, e), q)

# LAW: the blocks of a frame that has an entry
def waits(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: E.Atoms(), +i: J.Among(ps, h, all), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}) -> Ea.Waits(ch, st, ps, h, all, f, g, as):
  Ea.waits(ch, st, ps, h, all, f, f0, g, as, i, Jb.ok.start(st, ps, O(st, ps), K.p2.fst(Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), Tr(H.Prog.is_framed(Fs.Prog{st, ps})), good)), S.named(st, ps, good), S.framed(st, ps, good),
    few(all, h, f, Gb.Hoist{f0, g, as}, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, S.named(st, ps, good))), q), q)

def ret.early(+st: Bls(), +ps: Pts(), +ch: Bool, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +g: Nt.Fn, +as: E.Atoms(), +v: Fl.Val, +vs: Fl.Val, +xs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +x: {Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as) == Some{xs} : Vm()}, r: Ea.Waits(ch, st, ps, h, all, f, g, as)) ->
  SR(st, ps, 1n+ww, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, fs}), Fl.Step.ret(N(st, ps, ch), v, Con{Fl.Frame{Gb.Fn.early(f), vs}, Con{Fl.Frame{g, xs}, gs}})):
  (+n, r1) = r
  (+c, r2) = r1
  (r3, r4) = r2
  (ea, eb) = r3
  (o, r5) = r4
  (a, b) = r5
  %Equal.sym(May(), Fl.Block.find(O(st, ps), f), Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}}, ea) : SR(st, ps, 1n+ww, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs), Fl.Step.ret(N(st, ps, ch), v, Con{Fl.Frame{Gb.Fn.early(f), vs}, Con{Fl.Frame{g, xs}, gs}}))
  %Equal.sym(May(), Fl.Block.find(N(st, ps, ch), Gb.Fn.early(f)), Some{Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, C(c, H.Home.hoists(all))}}, eb) :
    SR(st, ps, 1n+ww, Fl.Step.start(Nat.is_eq(n, 1n+Fl.Val.length(vs)), Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fs), Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{Fl.Frame{g, xs}, gs}))
  ret.early.if(Nat.is_eq(n, 1n+Fl.Val.length(vs)), st, ps, h, all, i, g, as, c, n, v, vs, xs, ww, fs, gs, sk, {==}, o, a, b, x)

def ret(fs: Frs(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +v: Fl.Val, +ww: Nat, +gs: Frs(), sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.ret(O(st, ps), v, fs), Fl.Step.ret(N(st, ps, ch), v, gs)):
  match fs sk:
    case Nil{} Tuple{+a, b}:
      %Equal.sym(Frs(), gs, Nil{}, b) : SR(st, ps, ww, Fl.Step.done{v}, Fl.Step.ret(N(st, ps, ch), v, _))
      ({==}, a)
    case Con{Fl.Frame{+f, +vs}, +rest} Inl{Tuple{+hs, Tuple{e, +k}}}:
      %Equal.sym(Frs(), gs, Con{Fl.Frame{f, vs}, hs}, e) : SR(st, ps, ww, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, rest}), Fl.Step.ret(N(st, ps, ch), v, _))
      S.enter(st, ps, good, ch, f, Fl.Way.frame{}, Fl.Val.con{v, vs}, ww, rest, hs, k)
    case Con{Fl.Frame{+f, +vs}, +rest} Inr{Tuple{+h, Tuple{+all, Tuple{+g, Tuple{+as, Tuple{+xs, Tuple{+u, Tuple{+hs, Tuple{+i, Tuple{+q, Tuple{+x, Tuple{+d, Tuple{+e, +k}}}}}}}}}}}}}:
      %Equal.sym(Nat, ww, 1n+u, d) : SR(st, ps, _, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, rest}), Fl.Step.ret(N(st, ps, ch), v, gs))
      %Equal.sym(Frs(), gs, Con{Fl.Frame{Gb.Fn.early(f), vs}, Con{Fl.Frame{g, xs}, hs}}, e) : SR(st, ps, 1n+u, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, rest}), Fl.Step.ret(N(st, ps, ch), v, _))
      ret.early(st, ps, ch, h, all, i, f, g, as, v, vs, xs, u, rest, hs, k, x, waits(st, ps, good, ch, h, all, f, f, g, as, i, q))

def eval.pair(z: Bool, +st: Bls(), +ps: Pts(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.eval.pair(z, q, a, b, fs), Fl.Step.eval.pair(z, q, a, b, gs)):
  match z:
    case True{}:
      eval.next(st, ps, Fl.Val.con{b, Fl.Val.nil{}}, Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}, ww, fs, gs, sk)
    case False{}:
      eval.next(st, ps, Fl.Val.con{a, Fl.Val.nil{}}, Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}, ww, fs, gs, sk)

def eval.two(tw: Maybe<&2, Fl.Two>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +v: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.eval.two(O(st, ps), tw, v, fs), Fl.Step.eval.two(N(st, ps, ch), tw, v, gs)):
  match tw:
    case None{}:
      ret(fs, st, ps, good, ch, v, ww, gs, sk)
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), st, ps, q, a, b, ww, fs, gs, sk)

def eval.run(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.eval.if(False{}, O(st, ps), v, fs), Fl.Step.eval.if(False{}, N(st, ps, ch), v, gs)):
  match v:
    case Fl.Val.lab{+k0}:
      eval.two(Fl.Val.two(Fl.Val.lab{k0}), st, ps, good, ch, Fl.Val.lab{k0}, ww, fs, gs, sk)
    case Fl.Val.rfl{}:
      eval.two(Fl.Val.two(Fl.Val.rfl{}), st, ps, good, ch, Fl.Val.rfl{}, ww, fs, gs, sk)
    case Fl.Val.opq{}:
      eval.two(Fl.Val.two(Fl.Val.opq{}), st, ps, good, ch, Fl.Val.opq{}, ww, fs, gs, sk)
    case Fl.Val.tup{+q0, +a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.tup{q0, a0, b0}), st, ps, good, ch, Fl.Val.tup{q0, a0, b0}, ww, fs, gs, sk)
    case Fl.Val.ctor{+k0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.ctor{k0, v0}), st, ps, good, ch, Fl.Val.ctor{k0, v0}, ww, fs, gs, sk)
    case Fl.Val.nat{+n0}:
      eval.two(Fl.Val.two(Fl.Val.nat{n0}), st, ps, good, ch, Fl.Val.nat{n0}, ww, fs, gs, sk)
    case Fl.Val.u32{+x0}:
      eval.two(Fl.Val.two(Fl.Val.u32{x0}), st, ps, good, ch, Fl.Val.u32{x0}, ww, fs, gs, sk)
    case Fl.Val.word{+n0, +w0}:
      eval.two(Fl.Val.two(Fl.Val.word{n0, w0}), st, ps, good, ch, Fl.Val.word{n0, w0}, ww, fs, gs, sk)
    case Fl.Val.odd{+k0}:
      eval.two(Fl.Val.two(Fl.Val.odd{k0}), st, ps, good, ch, Fl.Val.odd{k0}, ww, fs, gs, sk)
    case Fl.Val.fun{+f0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.fun{f0, v0}), st, ps, good, ch, Fl.Val.fun{f0, v0}, ww, fs, gs, sk)
    case Fl.Val.exp{+f0, +v0}:
      S.enter(st, ps, good, ch, f0, Fl.Way.exp{}, v0, ww, fs, gs, sk)
    case Fl.Val.nil{}:
      eval.two(Fl.Val.two(Fl.Val.nil{}), st, ps, good, ch, Fl.Val.nil{}, ww, fs, gs, sk)
    case Fl.Val.con{+a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.con{a0, b0}), st, ps, good, ch, Fl.Val.con{a0, b0}, ww, fs, gs, sk)

def eval.if(z: Bool, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +v: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.eval.if(z, O(st, ps), v, fs), Fl.Step.eval.if(z, N(st, ps, ch), v, gs)):
  match z:
    case True{}:
      ret(fs, st, ps, good, ch, v, ww, gs, sk)
    case False{}:
      eval.run(v, st, ps, good, ch, ww, fs, gs, sk)

# Calls
# -----

def app.if(z: Bool, +y: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, ww, Fl.Step.app.if(z, y, c, vs, fs), Fl.Step.app.if(z, y, C(c, t), vs, gs)):
  match z:
    case True{}:
      S.start(y, st, ps, h, all, t, c, vs, ww, fs, gs, sk, gc)
    case False{}:
      Unit{}

def app.way(w: Fl.Way, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +d: Bool, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, ww, Fl.Step.app.enter(Some{Fl.Block{f, w, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{Fl.Block{f, w, n, C(c, t)}}, d, vs, gs)):
  match w:
    case Fl.Way.fun{+d2}:
      app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), st, ps, h, all, t, c, vs, ww, fs, gs, sk, gc)
    case Fl.Way.run{}:
      Unit{}
    case Fl.Way.exp{}:
      Unit{}
    case Fl.Way.frame{}:
      Unit{}

def app.still(+st: Bls(), +ps: Pts(), +a: Fl.Block, +b: Fl.Block, +d: Bool, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), r: E.Still(ps, a, b)) -> SR(st, ps, ww, Fl.Step.app.enter(Some{a}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, gs)):
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (gc, r8) = r7
  (ea, eb) = r8
  %Equal.sym(Fl.Block, a, Fl.Block{f1, w1, n, c}, ea) : SR(st, ps, ww, Fl.Step.app.enter(Some{_}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, gs))
  %Equal.sym(Fl.Block, b, Fl.Block{f1, w1, n, C(c, t)}, eb) : SR(st, ps, ww, Fl.Step.app.enter(Some{Fl.Block{f1, w1, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{_}, d, vs, gs))
  app.way(w1, st, ps, h, all, t, f1, n, c, d, vs, ww, fs, gs, sk, gc)

def app.of(a: May(), b: May(), +st: Bls(), +ps: Pts(), +d: Bool, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), r: E.Entered(ps, a, b)) -> SR(st, ps, ww, Fl.Step.app.enter(a, d, vs, fs), Fl.Step.app.enter(b, d, vs, gs)):
  match a b r:
    case None{} _ _:
      Unit{}
    case Some{+x} Some{+y} z:
      app.still(st, ps, x, y, d, vs, ww, fs, gs, sk, z)
    case Some{+x} None{} z:
      Empty.absurd(SR(st, ps, ww, Fl.Step.app.enter(Some{x}, d, vs, fs), Fl.Step.app.enter(None{}, d, vs, gs)), z)

def app(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +d: Bool, +y: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.app(O(st, ps), d, v, y, fs), Fl.Step.app(N(st, ps, ch), d, v, y, gs)):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      app.of(Fl.Block.find(O(st, ps), f0), Fl.Block.find(N(st, ps, ch), f0), st, ps, d, Fl.Val.con{y, v0}, ww, fs, gs, sk, S.entered(st, ps, good, ch, f0))
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

# the rest of a call waits on both stacks
def rest(xs: Fl.Val, +ps: Pts(), +z: Bool, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> Sk(ps, ww, Fl.Step.apply.rest(z, xs, fs), Fl.Step.apply.rest(z, xs, gs)):
  match xs:
    case Fl.Val.lab{+k0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.rfl{}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.opq{}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.ctor{+k0, +v0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.nat{+n0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.u32{+x0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.word{+n0, +w0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.odd{+k0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.fun{+f0, +v0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.exp{+f0, +v0}:
      Inl{(gs, ({==}, sk))}
    case Fl.Val.nil{}:
      sk
    case Fl.Val.con{+a0, +b0}:
      Inl{(gs, ({==}, sk))}

def apply.if(d: Bool, z: Bool, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +v: Fl.Val, +y: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.apply.if(d, z, O(st, ps), v, y, fs), Fl.Step.apply.if(d, z, N(st, ps, ch), v, y, gs)):
  match d z:
    case True{} _:
      app(v, st, ps, good, ch, True{}, y, ww, fs, gs, sk)
    case False{} False{}:
      app(v, st, ps, good, ch, False{}, y, ww, fs, gs, sk)
    case False{} True{}:
      eval.next(st, ps, Fl.Val.con{y, Fl.Val.nil{}}, Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}, ww, fs, gs, sk)

def apply.rest(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +d: Bool, +z: Bool, +v: Fl.Val, +y: Fl.Val, +xs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) ->
  SR(st, ps, ww, Fl.Step.apply.if(d, z, O(st, ps), v, y, Fl.Step.apply.rest(z, xs, fs)), Fl.Step.apply.if(d, z, N(st, ps, ch), v, y, Fl.Step.apply.rest(z, xs, gs))):
  apply.if(d, z, st, ps, good, ch, v, y, ww, Fl.Step.apply.rest(z, xs, fs), Fl.Step.apply.rest(z, xs, gs), rest(xs, ps, z, ww, fs, gs, sk))

def apply.tail(b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +k: List<&2, Word(8n)>, +z: Bool, +v: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, fs), Fl.Step.apply(N(st, ps, ch), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, gs)):
  match b:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      apply.rest(st, ps, good, ch, Sd.Name.is_eq(k, Cd.Name.quan(True{})), z, v, a0, b0, ww, fs, gs, sk)

def apply.con(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +z: Bool, +v: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{a, b}, fs), Fl.Step.apply(N(st, ps, ch), z, v, Fl.Val.con{a, b}, gs)):
  match a:
    case Fl.Val.lab{+k0}:
      apply.tail(b, st, ps, good, ch, k0, z, v, ww, fs, gs, sk)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def apply(xs: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +z: Bool, +v: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.apply(O(st, ps), z, v, xs, fs), Fl.Step.apply(N(st, ps, ch), z, v, xs, gs)):
  match xs:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      ret(fs, st, ps, good, ch, v, ww, gs, sk)
    case Fl.Val.con{+a0, +b0}:
      apply.con(a0, b0, st, ps, good, ch, z, v, ww, fs, gs, sk)

def min.of(m: Maybe<Bk.Term>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.min.of(m, O(st, ps), fs), Fl.Step.min.of(m, N(st, ps, ch), gs)):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Term.Var{+i}}:
      Unit{}
    case Some{Bk.Term.Ref{+k}}:
      Unit{}
    case Some{Bk.Term.Ann{+a, +b}}:
      Unit{}
    case Some{Bk.Term.Let{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Typ{+a}}:
      Unit{}
    case Some{Bk.Term.Min{+a, +b}}:
      Unit{}
    case Some{Bk.Term.All{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Lam{+q, +a}}:
      Unit{}
    case Some{Bk.Term.App{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Sig{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Tup{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Prj{+a}}:
      Unit{}
    case Some{Bk.Term.Enu{+ks}}:
      Unit{}
    case Some{Bk.Term.Lab{+k}}:
      ret(fs, st, ps, good, ch, Fl.Val.lab{k}, ww, gs, sk)
    case Some{Bk.Term.Mat{+k, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{+a, +b, +c}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{+a, +b, +c}}:
      Unit{}

def min.right(b: Fl.Val, +k: List<&2, Word(8n)>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.min(Fl.Val.lab{k}, b, O(st, ps), fs), Fl.Step.min(Fl.Val.lab{k}, b, N(st, ps, ch), gs)):
  match b:
    case Fl.Val.lab{+k0}:
      min.of(El.Eval.meet(Bk.Term.Lab{k}, Bk.Term.Lab{k0}), st, ps, good, ch, ww, fs, gs, sk)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def min(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.Step.min(a, b, O(st, ps), fs), Fl.Step.min(a, b, N(st, ps, ch), gs)):
  match a:
    case Fl.Val.lab{+k0}:
      min.right(b, k0, st, ps, good, ch, ww, fs, gs, sk)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}
