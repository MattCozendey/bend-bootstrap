# The same of Native's own run, with no rule
# ==========================================
#
# As LEMMA stays of ./lanes_part_stays.bend, for run of ../../../../Compiler/Native/proofs/hop.bend. So a run that gives a word gives it in this function (only).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_part_stays.bend as Py

def Wds() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

# LEMMA
def passes(n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Funs(), +h: {Py.Calm(c) == True{} : Bool}) -> Py.Still(Ho.run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Py.in.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      Py.in.if(Nt.State.test(s, o, x, y, ls), _ => Ho.run(n0, a, ls, s, fs), _ => Ho.run(n0, b, ls, s, fs), passes(n0, a, ls, s, fs, K.and.l(Py.Calm(a), Py.Calm(b), h)), passes(n0, b, ls, s, fs, K.and.r(Py.Calm(a), Py.Calm(b), h)))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Py.in.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => Py.in.made(Nt.State.cell(s, t, ws), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Py.in.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs))), +b => Py.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs)), +w => Py.in.state(Nt.State.store(s, b, w), s2 => Ho.run(n0, d, ls, s2, fs), +s2 => passes(n0, d, ls, s2, fs, h))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Py.in.word(Nt.State.exp(s, e, ls), w => Ho.run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => passes(n0, d, ls, Nt.State.set(s, i, w), fs, h))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      Py.in.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs))), +q => Py.in.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs)), +b => Py.in.state(Nt.State.put(s, q, b), s2 => Ho.run(n0, d, ls, s2, fs), +s2 => passes(n0, d, ls, s2, fs, h))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Py.in.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => Py.in.made(Nt.State.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Py.in.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => Py.in.made(Nt.State.flat.grow(s, k), w => s2 => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, h)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Py.in.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Ho.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, h))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      Py.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs)), +w => Py.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Ho.run(n0, d, ls, s2, fs), +s2 => passes(n0, d, ls, s2, fs, h)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      Py.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Py.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Py.in.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, h))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Py.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, +w => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      Py.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, h), Py.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Py.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => Py.in.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Ho.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, h)))))
    case 0n Nt.Ins.jump{+f, +es}:
      K.ff(Py.Still(Ho.run(0n, Nt.Ins.jump{f, es}, ls, s, fs)), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      K.ff(Py.Still(Ho.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs)), h)
    case 0n Nt.Ins.goto{+i, +es}:
      K.ff(Py.Still(Ho.run(0n, Nt.Ins.goto{i, es}, ls, s, fs)), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Py.Still(Ho.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs)), h)
    case 0n Nt.Ins.ret{+e}:
      Py.in.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), +w => Unit{})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+_ Nt.Ins.ret{+e}:
      Py.in.word(Nt.State.exp(s, e, ls), w => Ho.done(w, s), +w => Unit{})
    case 1n+_ Nt.Ins.trap{}:
      Unit{}

# The end
# -------

def Is.ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def wrong(-A: Data, +w: Nt.Wd, +t: Nt.State, h: {Nt.Res.wrong{} == Nt.Res.ret{w, t} : Nt.Res}) -> A:
  K.ff(A, Equal.cong(Nt.Res, Bool, y => Is.ret(y), Nt.Res.wrong{}, Nt.Res.ret{w, t}, h))

def Done(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, t}:
      Ho.done(w, t)
    case r0:
      r0

def one(ws: Wds(), +s: Nt.State, +w: Nt.Wd, +t: Nt.State, k: Py.Still(Nt.Res.ret{Nt.Wd.flat{ws, 0n}, s}), h: {Ho.Last.word(ws, s) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Res.ret{Nt.Wd.flat{ws, 0n}, s} == Ho.done(w, t) : Nt.Res}:
  match ws k h:
    case Nil{} k0 _:
      Empty.absurd({Nt.Res.ret{Nt.Wd.flat{Nil{}, 0n}, s} == Ho.done(w, t) : Nt.Res}, k0)
    case Con{+x, Nil{}} _ h0:
      Equal.cong(Nt.Res, Nt.Res, r => Done(r), Nt.Res.ret{x, s}, Nt.Res.ret{w, t}, h0)
    case Con{+x, Con{+y, +r}} k0 _:
      Empty.absurd({Nt.Res.ret{Nt.Wd.flat{Con{x, Con{y, r}}, 0n}, s} == Ho.done(w, t) : Nt.Res}, k0)

def flat(n: Nat, +ws: Wds(), +s: Nt.State, +fs: Funs(), +w: Nt.Wd, +t: Nt.State, k: Py.Still(Nt.Res.ret{Nt.Wd.flat{ws, n}, s}), h: {Ho.Last.at(n, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Res.ret{Nt.Wd.flat{ws, n}, s} == Ho.done(w, t) : Nt.Res}:
  match n k h:
    case 0n k0 h0:
      one(ws, s, w, t, k0, h0)
    case 1n+(+p) k0 _:
      Empty.absurd({Nt.Res.ret{Nt.Wd.flat{ws, 1n+p}, s} == Ho.done(w, t) : Nt.Res}, k0)

def ends(r: Nt.Res, +fs: Funs(), +w: Nt.Wd, +t: Nt.State, k: Py.Still(r), h: {Ho.Last(r, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> {r == Ho.done(w, t) : Nt.Res}:
  match r k h:
    case Nt.Res.ret{Nt.Wd.flat{+ws, +n}, +s} k0 h0:
      flat(n, ws, s, fs, w, t, k0, h0)
    case Nt.Res.ret{Nt.Wd.word{+a1, +a2}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.word{a1, a2}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.ptr{+a1, +a2, +a3, +a4}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.ptr{a1, a2, a3, a4}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.ctor{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.ctor{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.odd{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.odd{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.lab{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.lab{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.rfl{}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.rfl{}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.opq{}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.opq{}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.nil{}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.nil{}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.nat{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.nat{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.u32{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.u32{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.fun{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.fun{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.exp{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.exp{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.none{}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.none{}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.hdr{+a1, +a2}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.hdr{a1, a2}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.fwd{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.fwd{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.adr{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.adr{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.num{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.num{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.arr{+a1, +a2, +a3, +a4}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.arr{a1, a2, a3, a4}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.slot{+a1, +a2}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.slot{a1, a2}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.ret{Nt.Wd.raw{+a1}, +s} _ h0:
      wrong({Nt.Res.ret{Nt.Wd.raw{a1}, s} == Ho.done(w, t) : Nt.Res}, w, t, h0)
    case Nt.Res.trap{} _ h0:
      K.ff({Nt.Res.trap{} == Ho.done(w, t) : Nt.Res}, Equal.cong(Nt.Res, Bool, y => Is.ret(y), Nt.Res.trap{}, Nt.Res.ret{w, t}, h0))
    case Nt.Res.wrong{} _ h0:
      K.ff({Nt.Res.wrong{} == Ho.done(w, t) : Nt.Res}, Equal.cong(Nt.Res, Bool, y => Is.ret(y), Nt.Res.wrong{}, Nt.Res.ret{w, t}, h0))
    case Nt.Res.more{} _ h0:
      K.ff({Nt.Res.more{} == Ho.done(w, t) : Nt.Res}, Equal.cong(Nt.Res, Bool, y => Is.ret(y), Nt.Res.more{}, Nt.Res.ret{w, t}, h0))

# LEMMA
def gives(+n: Nat, +c: Nt.Ins, +us: Wds(), +s: Nt.State, +fs: Funs(), +w: Nt.Wd, +t: Nt.State, +k: {Py.Calm(c) == True{} : Bool}, h: {Nt.Ins.run(n, c, us, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> {Ho.run(n, c, us, s, fs) == Ho.done(w, t) : Nt.Res}:
  ends(Ho.run(n, c, us, s, fs), fs, w, t, passes(n, c, us, s, fs, k), Equal.trans(Nt.Res, Ho.Last(Ho.run(n, c, us, s, fs), fs), Nt.Ins.run(n, c, us, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, us, s, fs), Ho.Last(Ho.run(n, c, us, s, fs), fs), Ho.last(n, c, us, s, fs)), h))
