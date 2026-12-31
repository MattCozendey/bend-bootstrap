# Codes that write past the first cell
# ====================================
#
# As low_kept.bend, for a code that writes to addresses in its locals. A flag says of a local that it is such an address: the one that
# a cell starts at next, or a later one. check is a test of the code. A code that passes it leaves the low words and the slots alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ./closed.bend as Cl
import ./main_end_spec.bend as Es
import ./end_funs.bend as Fd
import ./low_kept.bend as Lo
import ./low_strict.bend as Lw

def Flags() -> Data:
  List<&2, Bool>

# Locals
# ------

def snoc(fs: Flags(), b: Bool) -> Flags():
  match fs:
    case Nil{}:
      [b]
    case Con{f, rest}:
      Con{f, snoc(rest, b)}

def flag(fs: Flags(), i: Nat) -> Bool:
  match fs i:
    case Nil{} _:
      False{}
    case Con{f, _} 0n:
      f
    case Con{_, rest} 1n+j:
      flag(rest, j)

# the word x, when its flag is set
def One(+k: Nat, b: Bool, +x: Nt.Wd) -> Data:
  match b:
    case True{}:
      Lo.Far(k, Some{x})
    case False{}:
      Unit

def Locs(+k: Nat, fs: Flags(), ls: Lo.Ws()) -> Data:
  match fs ls:
    case Nil{} Nil{}:
      Unit
    case Con{b, rest} Con{+x, more}:
      Gc.And(One(k, b, x), Locs(k, rest, more))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

def locs.snoc(+k: Nat, fs: Flags(), ls: Lo.Ws(), +b: Bool, +x: Nt.Wd, h: Locs(k, fs, ls), o: One(k, b, x)) -> Locs(k, snoc(fs, b), Nt.Wds.snoc(ls, x)):
  match fs ls h:
    case Nil{} Nil{} _:
      (o, Unit{})
    case Con{_, +rest} Con{+y, +more} Tuple{a, h}:
      (a, locs.snoc(k, rest, more, b, x, h, o))
    case Nil{} Con{+y, +more} no:
      Empty.absurd(Locs(k, snoc(Nil{}, b), Nt.Wds.snoc(Con{y, more}, x)), no)
    case Con{+f, +rest} Nil{} no:
      Empty.absurd(Locs(k, snoc(Con{f, rest}, b), Nt.Wds.snoc(Nil{}, x)), no)

def one.some(+k: Nat, b: Bool, +x: Nt.Wd, h: One(k, b, x), i: Cl.T(b)) -> Lo.Far(k, Some{x}):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Lo.Far(k, Some{x}), i)

def locs.at(+k: Nat, fs: Flags(), ls: Lo.Ws(), j: Nat, h: Locs(k, fs, ls), +i: Cl.T(flag(fs, j))) -> Lo.Far(k, Nt.Wds.get(ls, j)):
  match fs ls j h:
    case Nil{} +ls0 +j0 _:
      K.ff(Lo.Far(k, Nt.Wds.get(ls0, j0)), i)
    case Con{+b, _} Con{+x, _} 0n Tuple{a, _}:
      one.some(k, b, x, a, i)
    case Con{_, +rest} Con{_, +more} 1n+(+p) Tuple{_, h}:
      locs.at(k, rest, more, p, h, i)
    case Con{+b, +rest} Nil{} +p no:
      Empty.absurd(Lo.Far(k, Nt.Wds.get(Nil{}, p)), no)

# Addresses
# ---------

def is.far(e: Nt.Exp, +fs: Flags()) -> Bool:
  match e:
    case Nt.Exp.loc{i}:
      flag(fs, i)
    case Nt.Exp.reg{0n}:
      True{}
    case Nt.Exp.op{Nt.Op.plus{}, y, _}:
      is.far(y, fs)
    case Nt.Exp.op{Nt.Op.at{}, y, _}:
      is.far(y, fs)
    case _:
      False{}

def far.place(+k: Nat, p: Nt.Place, le: Gc.Le(Nat.add(k, 24n), Db.Place.a(p))) -> Lo.Far(k, Nt.Wd.fit(Nt.Place.adr(p))):
  match p:
    case Nt.Place{+a, _}:
      Lo.far.fit(Nt.Nat.fits(a), k, a, le)

def far.at(+k: Nat, +a: Nat, v: Maybe<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, 24n), a)) -> Lo.Far(k, Nt.Exp.op.run(Nt.Op.at{}, Some{Nt.Wd.adr{a}}, v)):
  match v:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      far.place(k, Nt.Place.of(n, a), K.le.trans(Nat.add(k, 24n), a, Db.Place.a(Nt.Place.of(n, a)), le, Db.place.low(n, a)))
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}

def op.plus(+k: Nat, w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, f: Lo.Far(k, w)) -> Lo.Far(k, Nt.Exp.op.run(Nt.Op.plus{}, w, v)):
  match w f:
    case Some{+x} Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.adr{a}, ex) : Lo.Far(k, Nt.Exp.op.run(Nt.Op.plus{}, Some{_}, v))
      Lo.far.plus(k, a, v, le)
    case None{} _:
      Unit{}

def op.at(+k: Nat, w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, f: Lo.Far(k, w)) -> Lo.Far(k, Nt.Exp.op.run(Nt.Op.at{}, w, v)):
  match w f:
    case Some{+x} Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.adr{a}, ex) : Lo.Far(k, Nt.Exp.op.run(Nt.Op.at{}, Some{_}, v))
      far.at(k, a, v, le)
    case None{} _:
      Unit{}

def far.first(+k: Nat, +gs: Lo.Ws(), hi: Lo.High(k, gs)) -> Lo.Far(k, Nt.Wds.get(gs, 0n)):
  match hi:
    case Tuple{+a, Tuple{+rest, Tuple{e, le}}}:
      %Equal.sym(Lo.Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Lo.Far(k, Nt.Wds.get(_, 0n))
      (a, ({==}, le))

def far.run(e: Nt.Exp, +fs: Flags(), +k: Nat, +ls: Lo.Ws(), +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, +hl: Locs(k, fs, ls), +hi: Lo.High(k, gs), +i: Cl.T(is.far(e, fs))) -> Lo.Far(k, Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{+j}:
      locs.at(k, fs, ls, j, hl, i)
    case Nt.Exp.reg{0n}:
      far.first(k, gs, hi)
    case Nt.Exp.op{Nt.Op.plus{}, +y, +z}:
      op.plus(k, Nt.Exp.run(y, ls, m, gs, pages), Nt.Exp.run(z, ls, m, gs, pages), far.run(y, fs, k, ls, m, gs, pages, hl, hi, i))
    case Nt.Exp.op{Nt.Op.at{}, +y, +z}:
      op.at(k, Nt.Exp.run(y, ls, m, gs, pages), Nt.Exp.run(z, ls, m, gs, pages), far.run(y, fs, k, ls, m, gs, pages, hl, hi, i))
    case Nt.Exp.imm{+c0}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.imm{c0}, ls, m, gs, pages)), i)
    case Nt.Exp.load{+c0, +c1}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.load{c0, c1}, ls, m, gs, pages)), i)
    case Nt.Exp.field{+c0, +c1, +c2}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.field{c0, c1, c2}, ls, m, gs, pages)), i)
    case Nt.Exp.byte{+c0, +c1}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.byte{c0, c1}, ls, m, gs, pages)), i)
    case Nt.Exp.if{+c0, +c1, +c2, +c3, +c4}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.if{c0, c1, c2, c3, c4}, ls, m, gs, pages)), i)
    case Nt.Exp.reg{1n+(+j)}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.reg{1n+j}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.q1{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.q1{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.succ{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.succ{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.cons{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.cons{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.snoc{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.snoc{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.to_u32{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.to_u32{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.label{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.label{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.build{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.build{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.odd{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.odd{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.data{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.data{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.prim{+o0}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.prim{o0}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.move{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.move{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.adr{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.adr{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.fwd{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.fwd{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.size{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.size{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.minus{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.minus{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.span{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.span{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.add{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.add{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.sub{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.sub{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.half{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.half{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.words{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.words{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.slot{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.slot{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.left{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.left{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.right{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.right{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.from{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.from{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.count{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.count{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.arr{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.arr{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.num{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.num{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.mul{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.mul{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.u32_of_num{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.u32_of_num{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.share{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.share{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.keep{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.keep{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.own{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.own{}, y, z}, ls, m, gs, pages)), i)
    case Nt.Exp.op{Nt.Op.fresh{}, +y, +z}:
      K.ff(Lo.Far(k, Nt.Exp.run(Nt.Exp.op{Nt.Op.fresh{}, y, z}, ls, m, gs, pages)), i)

def far.exp(+e: Nt.Exp, +fs: Flags(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), h: Lo.Safe(k, m0, s), +i: Cl.T(is.far(e, fs))) -> Lo.Far(k, Nt.State.exp(s, e, ls)):
  match s h:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{+hi, _}:
      far.run(e, fs, k, ls, m, gs, pages, hl, hi, i)

# the word of e with the flag of e
def word.if(+k: Nat, +m0: Lo.Ws(), b: Bool, w: Maybe<&2, Nt.Wd>, f: @i: Cl.T(b) -> Lo.Far(k, w), -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> One(k, b, x) -> Lo.P(k, m0, g(x))) -> Lo.P(k, m0, Nt.Res.word(w, x => g(x))):
  match b w:
    case True{} Some{+x}:
      h(x)(f({==}))
    case False{} Some{+x}:
      h(x)(Unit{})
    case True{} None{}:
      Unit{}
    case False{} None{}:
      Unit{}

# Arguments
# ---------

def args.are(es: List<&2, Nt.Exp>, gs: Flags(), +fs: Flags()) -> Bool:
  match es gs:
    case Nil{} Nil{}:
      True{}
    case Con{e, rest} Con{g, more}:
      Bool.and(Bool.or(Bool.not(g), is.far(e, fs)), args.are(rest, more, fs))
    case Nil{} Con{_, _}:
      False{}
    case Con{_, _} Nil{}:
      False{}

# the words, when there are some
def Some.locs(+k: Nat, +gs: Flags(), ws: Maybe<&2, Lo.Ws()>) -> Data:
  match ws:
    case Some{+xs}:
      Locs(k, gs, xs)
    case None{}:
      Unit

def cons.locs(+k: Nat, g: Bool, +more: Flags(), w: Maybe<&2, Nt.Wd>, ws: Maybe<&2, Lo.Ws()>, f: @i: Cl.T(g) -> Lo.Far(k, w), r: Some.locs(k, more, ws)) -> Some.locs(k, Con{g, more}, Nt.Wds.cons(w, ws)):
  match g w ws:
    case True{} Some{+x} Some{+xs}:
      (f({==}), r)
    case False{} Some{+x} Some{+xs}:
      (Unit{}, r)
    case True{} None{} Some{_}:
      Unit{}
    case True{} None{} None{}:
      Unit{}
    case True{} Some{_} None{}:
      Unit{}
    case False{} None{} Some{_}:
      Unit{}
    case False{} None{} None{}:
      Unit{}
    case False{} Some{_} None{}:
      Unit{}

def imp(g: Bool, +b: Bool, h: Cl.T(Bool.or(Bool.not(g), b)), i: Cl.T(g)) -> Cl.T(b):
  match g:
    case True{}:
      h
    case False{}:
      K.ff(Cl.T(b), i)

def args.run(es: List<&2, Nt.Exp>, gs: Flags(), +fs: Flags(), +k: Nat, +ls: Lo.Ws(), +m: Lo.Ws(), +rs: Lo.Ws(), +pages: Nat, +hl: Locs(k, fs, ls), +hi: Lo.High(k, rs), +i: Cl.T(args.are(es, gs, fs))) -> Some.locs(k, gs, Nt.Exp.runs(es, ls, m, rs, pages)):
  match es gs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+e, +rest} Con{+g, +more}:
      +a = Bool.or(Bool.not(g), is.far(e, fs))
      cons.locs(k, g, more, Nt.Exp.run(e, ls, m, rs, pages), Nt.Exp.runs(rest, ls, m, rs, pages), j => far.run(e, fs, k, ls, m, rs, pages, hl, hi, imp(g, is.far(e, fs), K.and.l(a, args.are(rest, more, fs), i), j)),
        args.run(rest, more, fs, k, ls, m, rs, pages, hl, hi, K.and.r(a, args.are(rest, more, fs), i)))
    case Nil{} Con{+g, +more}:
      K.ff(Some.locs(k, Con{g, more}, Nt.Exp.runs(Nil{}, ls, m, rs, pages)), i)
    case Con{+e, +rest} Nil{}:
      K.ff(Some.locs(k, Nil{}, Nt.Exp.runs(Con{e, rest}, ls, m, rs, pages)), i)

def args.exps(+es: List<&2, Nt.Exp>, +gs: Flags(), +fs: Flags(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), h: Lo.Safe(k, m0, s), +i: Cl.T(args.are(es, gs, fs))) -> Some.locs(k, gs, Nt.State.exps(s, es, ls)):
  match s h:
    case Nt.State{+m, +rs, +pages, _, _} Tuple{+hi, _}:
      args.run(es, gs, fs, k, ls, m, rs, pages, hl, hi, i)

def words.locs(+k: Nat, +m0: Lo.Ws(), +gs: Flags(), w: Maybe<&2, Lo.Ws()>, q: Some.locs(k, gs, w), -f: Lo.Ws() -> Nt.Res, h: @+x: Lo.Ws() -> Locs(k, gs, x) -> Lo.P(k, m0, f(x))) -> Lo.P(k, m0, Nt.Res.words(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)(q)
    case None{}:
      Unit{}

# Functions
# ---------

# the function u with the flags of its words
type Sig is Data:
  Sig{u: Nat, fs: Flags()}

def Sigs() -> Data:
  List<&2, Sig>

def sig.at(us: Sigs(), +u: Nat) -> Maybe<&2, Flags()>:
  match us:
    case Nil{}:
      None{}
    case Con{Sig{v, fs}, rest}:
      Bool.pick(Maybe<&2, Flags()>, Nat.is_eq(v, u), Some{fs}, sig.at(rest, u))

# Rt.ensure, Rt.byte and Rt.strict, for any words
def Known() -> Cl.Us():
  [8n, 28n, 31n]

def sig.takes(m: Maybe<&2, Flags()>, +es: List<&2, Nt.Exp>, +fs: Flags()) -> Bool:
  match m:
    case Some{gs}:
      args.are(es, gs, fs)
    case None{}:
      False{}

def is.call(+us: Sigs(), +u: Nat, +es: List<&2, Nt.Exp>, +fs: Flags()) -> Bool:
  Bool.or(Cl.has(Known(), u), sig.takes(sig.at(us, u), es, fs))

def is.zero(a: Nt.Exp, i: Nat) -> Bool:
  match a i:
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 0n:
      True{}
    case _ _:
      False{}

def Fn.check(f: Nt.Fn, +us: Sigs(), +es: List<&2, Nt.Exp>, +fs: Flags()) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      is.call(us, u, es, fs)
    case Nt.Fn.def{_, _, _}:
      False{}

# the test of a code whose locals have the flags fs
def check(c: Nt.Ins, +us: Sigs(), +fs: Flags()) -> Bool:
  match c:
    case Nt.Ins.let{+e, d}:
      check(d, us, snoc(fs, is.far(e, fs)))
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.and(check(h, us, fs), check(m, us, fs))
    case Nt.Ins.cell{_, _, d}:
      check(d, us, snoc(fs, False{}))
    case Nt.Ins.call{+u, +es, d}:
      Bool.and(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})))
    case Nt.Ins.fix{_, _, _, _, +u, +es, d}:
      Bool.and(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})))
    case Nt.Ins.store{+a, +i, _, d}:
      Bool.and(Bool.or(is.zero(a, i), is.far(a, fs)), check(d, us, fs))
    case Nt.Ins.set{0n, +e, d}:
      Bool.and(is.far(e, fs), check(d, us, fs))
    case Nt.Ins.set{1n+_, _, d}:
      check(d, us, fs)
    case Nt.Ins.put{+a, _, _, d}:
      Bool.and(is.far(a, fs), check(d, us, fs))
    case Nt.Ins.grow{_, d}:
      check(d, us, snoc(fs, False{}))
    case Nt.Ins.flat_get{_, d}:
      check(d, us, snoc(fs, False{}))
    case Nt.Ins.flat_set{_, _, _}:
      False{}
    case Nt.Ins.flat_grow{_, _}:
      False{}
    case Nt.Ins.jump{f, +es}:
      Fn.check(f, us, es, fs)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def Fun.check(d: Maybe<&2, Nt.Fun>, +us: Sigs(), +fs: Flags()) -> Bool:
  match d:
    case Some{Nt.Fun{_, _, c}}:
      check(c, us, fs)
    case None{}:
      True{}

def Checks(ts: Sigs(), +us: Sigs(), +gs: Cl.Funs()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Sig{+u, +fs}, rest}:
      Gc.And(Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, fs)), Checks(rest, us, gs))

def checks.if(b: Bool, +v: Nat, +u: Nat, +fs: Flags(), +rs: Flags(), +m: Maybe<&2, Flags()>, +us: Sigs(), +gs: Cl.Funs(), +e: {Nat.is_eq(v, u) == b : Bool}, +a: Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{v}), us, fs)), k: @i: {m == Some{rs} : Maybe<&2, Flags()>} -> Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)), h: {Bool.pick(Maybe<&2, Flags()>, b, Some{fs}, m) == Some{rs} : Maybe<&2, Flags()>}) ->
  Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)):
  match b:
    case True{}:
      %K.some.inj(Flags(), fs, rs, h) : Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, _))
      %K.eq.nat(v, u, e) : Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{_}), us, fs))
      a
    case False{}:
      k(h)

def checks.at(ts: Sigs(), +us: Sigs(), +gs: Cl.Funs(), +u: Nat, +rs: Flags(), +a: Checks(ts, us, gs), h: {sig.at(ts, u) == Some{rs} : Maybe<&2, Flags()>}) -> Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)):
  match ts:
    case Nil{}:
      K.none.some(Flags(), Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)), rs, h)
    case Con{Sig{+v, +fs}, +rest}:
      (+b, +c) = a
      checks.if(Nat.is_eq(v, u), v, u, fs, rs, sig.at(rest, u), us, gs, {==}, b, i => checks.at(rest, us, gs, u, rs, c, i), h)

def code.if(z: Bool, +c: Nt.Ins, +b: Nt.Ins, +us: Sigs(), +fs: Flags(), e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, w: Cl.T(check(c, us, fs))) -> Cl.T(check(b, us, fs)):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : Cl.T(check(_, us, fs))
      w
    case False{}:
      K.none.some(Nt.Ins, Cl.T(check(b, us, fs)), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, +us: Sigs(), +fs: Flags(), e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, w: Cl.T(Fun.check(d, us, fs))) -> Cl.T(check(b, us, fs)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), c, b, us, fs, e, w)
    case None{}:
      K.none.some(Nt.Ins, Cl.T(check(b, us, fs)), b, e)

# Rt.ensure writes nothing
def ensure.tame(x: Ss.Fix) -> Lo.Tames([8n], [8n], Nil{}, Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, _, _}:
      (Lo.tame.of(Lw.Fun.code(Rt.Fun.ensure(y)), [8n], Nil{}, {==}), Unit{})

def ensure(+n: Nat, +x: Ss.Fix, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s)) -> Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, ws, s, Ss.Fix.fs(x))):
  Lw.fun.own(k, m0, [8n], x, ensure.tame(x), Rt.Rt.ensure(), {==}, n, ws, s, h)

def moved(+x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +n: Nat, +u: Nat, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +i: Cl.T(Cl.has(Es.Us(), u)), p: Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)))) -> Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs)):
  %Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)), Fd.same(gs, x, ag, n, u, ws, s, i)) : Lo.P(k, m0, _)
  p

def known.if(a: Bool, b: Bool, +x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +u: Nat, +n: Nat, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s), +ea: {Nat.is_eq(8n, u) == a : Bool}, +eb: {Nat.is_eq(28n, u) == b : Bool}, i: Cl.T(Bool.or(a, Bool.or(b, Bool.or(Nat.is_eq(31n, u), False{}))))) -> Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs)):
  match a b:
    case True{} _:
      %K.eq.nat(8n, u, ea) : Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{_}, ws, s, gs))
      moved(x, gs, ag, n, 8n, ws, s, k, m0, {==}, ensure(n, x, ws, s, k, m0, h))
    case False{} True{}:
      %K.eq.nat(28n, u, eb) : Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{_}, ws, s, gs))
      moved(x, gs, ag, n, 28n, ws, s, k, m0, {==}, Lw.byte(n, x, ws, s, k, m0, h))
    case False{} False{}:
      %Lw.only(u, i) : Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{_}, ws, s, gs))
      moved(x, gs, ag, n, 31n, ws, s, k, m0, {==}, Lw.strict(n, x, ws, s, k, m0, h))

def known(+x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +u: Nat, +n: Nat, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s), i: Cl.T(Cl.has(Known(), u))) -> Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs)):
  known.if(Nat.is_eq(8n, u), Nat.is_eq(28n, u), x, gs, ag, u, n, ws, s, k, m0, h, {==}, {==}, i)

# Runs
# ----

# a call of u with the expressions es, when the codes with p steps keep the words
def calls(b: Bool, m: Maybe<&2, Flags()>, +x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +us: Sigs(), +a: Checks(us, us, gs), +u: Nat, +p: Nat, +es: List<&2, Nt.Exp>, +fs: Flags(), +ls: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s),
  +eb: {Cl.has(Known(), u) == b : Bool}, +em: {sig.at(us, u) == m : Maybe<&2, Flags()>}, i: Cl.T(Bool.or(b, sig.takes(m, es, fs))), go: @+c: Nt.Ins -> @+rs: Flags() -> @+ws: Lo.Ws() -> Cl.T(check(c, us, rs)) -> Locs(k, rs, ws) -> Lo.P(k, m0, Nt.Ins.run(p, c, ws, s, gs))) ->
  Lo.P(k, m0, Nt.Res.words(Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs))):
  match b m:
    case True{} _:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs), +ws => known(x, gs, ag, u, p, ws, s, k, m0, h, eb))
    case False{} Some{+rs}:
      +d = Nt.Fun.find(gs, Nt.Fn.rt{u})
      words.locs(k, m0, rs, Nt.State.exps(s, es, ls), args.exps(es, rs, fs, k, m0, s, ls, hl, h, i), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs), +ws => +hw =>
        Lo.code(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(p, c, ws, s, gs), +c => e => go(c)(rs)(ws)(code.in(d, List.length(&2, Nt.Wd, ws), c, us, rs, e, checks.at(us, us, gs, u, rs, a, em)))(hw)))
    case False{} None{}:
      K.ff(Lo.P(k, m0, Nt.Res.words(Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs))), i)

def put.of(w: Maybe<&2, Nt.Wd>, +k: Nat, +m0: Lo.Ws(), +s: Nt.State, +a: Nat, +le: Gc.Le(Nat.add(k, 24n), a), +h: Lo.Safe(k, m0, s)) -> Lo.S(k, m0, Nt.State.put.of(w, s, a)):
  match w:
    case Some{+x}:
      Lo.store(k, m0, s, a, x, Inl{le}, h)
    case None{}:
      Unit{}

def place.num(+k: Nat, +m0: Lo.Ws(), +a: Nat, x: Maybe<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, 24n), a), -g: Nt.Place -> Nt.Res, h: @+p: Nt.Place -> Gc.Le(Nat.add(k, 24n), Db.Place.a(p)) -> Lo.P(k, m0, g(p))) -> Lo.P(k, m0, Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a}}, x), p => g(p))):
  match x:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      h(Nt.Place.of(n, a))(K.le.trans(Nat.add(k, 24n), a, Db.Place.a(Nt.Place.of(n, a)), le, Db.place.low(n, a)))
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}

# a call, and what comes after it
def calls.then(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Lo.Ws()>, +d: Maybe<&2, Nt.Fun>, +p: Nat, +s: Nt.State, +gs: Cl.Funs(), -g: Nt.Wd -> Nt.State -> Nt.Res, c: Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs)))), h: @+x: Nt.Wd -> @+t: Nt.State -> Lo.Safe(k, m0, t) -> Lo.P(k, m0, g(x)(t))) ->
  Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t))))):
  match w:
    case Some{+ws}:
      Lo.after.call(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t), c, h)
    case None{}:
      Unit{}

def calls.need(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Lo.Ws()>, +d: Maybe<&2, Nt.Fun>, +p: Nat, +s: Nt.State, +gs: Cl.Funs(), -g: Nt.Wd -> Nt.State -> Nt.Res, c: Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs)))), h: @+x: Nt.Wd -> @+t: Nt.State -> Lo.Safe(k, m0, t) -> Lo.P(k, m0, g(x)(t))) ->
  Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t))))):
  match w:
    case Some{+ws}:
      Lo.after.fix(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t), c, h)
    case None{}:
      Unit{}

def zero.if(a: Nt.Exp, i: Nat, h: Cl.T(is.zero(a, i))) -> Gc.And({a == Rt.A(0n) : Nt.Exp}, {i == 0n : Nat}):
  match a i:
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 0n:
      ({==}, {==})
    case Nt.Exp.loc{+c0} +j:
      K.ff(Gc.And({Nt.Exp.loc{c0} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.reg{+c0} +j:
      K.ff(Gc.And({Nt.Exp.reg{c0} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.load{+c0, +c1} +j:
      K.ff(Gc.And({Nt.Exp.load{c0, c1} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.field{+c0, +c1, +c2} +j:
      K.ff(Gc.And({Nt.Exp.field{c0, c1, c2} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.byte{+c0, +c1} +j:
      K.ff(Gc.And({Nt.Exp.byte{c0, c1} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.op{+c0, +c1, +c2} +j:
      K.ff(Gc.And({Nt.Exp.op{c0, c1, c2} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.if{+c0, +c1, +c2, +c3, +c4} +j:
      K.ff(Gc.And({Nt.Exp.if{c0, c1, c2, c3, c4} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.ptr{+w0, +w1, +w2, +w3}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.ptr{w0, w1, w2, w3}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.ctor{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.ctor{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.odd{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.odd{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.lab{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.lab{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.rfl{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.rfl{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.opq{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.opq{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.nil{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.nil{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.nat{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.nat{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.word{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.word{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.u32{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.u32{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.fun{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.fun{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.exp{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.exp{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.none{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.none{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.hdr{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.hdr{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.fwd{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.fwd{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.num{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.num{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.arr{+w0, +w1, +w2, +w3}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.arr{w0, w1, w2, w3}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.flat{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.flat{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.slot{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.slot{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.raw{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.raw{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.adr{1n+(+w0)}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.adr{1n+w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 1n+(+j):
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.adr{0n}} == Rt.A(0n) : Nt.Exp}, {1n+j == 0n : Nat}), h)

def zero.adr(+a: Nt.Exp, +i: Nat, +k: Nat, +m0: Lo.Ws(), +m: Lo.Ws(), +rs: Lo.Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ls: Lo.Ws(), z: Gc.And({a == Rt.A(0n) : Nt.Exp}, {i == 0n : Nat}), -g: Nat -> Nt.Res, go: @+q: Nat -> Lo.Out(k, q) -> Lo.P(k, m0, g(q))) ->
  Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(Nt.State{m, rs, pages, max, oks}, a, ls), i), q => g(q))):
  match z:
    case Tuple{ea, ei}:
      %Equal.sym(Nt.Exp, a, Rt.A(0n), ea) : Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(Nt.State{m, rs, pages, max, oks}, _, ls), i), q => g(q)))
      %Equal.sym(Nat, i, 0n, ei) : Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Some{Nt.Wd.adr{0n}}, _), q => g(q)))
      go(0n)(Inr{{==}})

# the address of a store
def store.adr(b: Bool, +a: Nt.Exp, +i: Nat, +fs: Flags(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s), +e: {is.zero(a, i) == b : Bool}, j: Cl.T(Bool.or(b, is.far(a, fs))), -g: Nat -> Nt.Res, go: @+q: Nat -> Lo.Out(k, q) -> Lo.P(k, m0, g(q))) ->
  Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), q => g(q))):
  match b s:
    case True{} Nt.State{+m, +gs, +pages, +max, +oks}:
      zero.adr(a, i, k, m0, m, gs, pages, max, oks, ls, zero.if(a, i, e), q => g(q), go)
    case False{} Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      Lo.adr(k, m0, Nt.State.exp(z, a, ls), i, far.exp(a, fs, k, m0, z, ls, hl, h, j), q => g(q), go)

# the place of a byte
def place.far(+k: Nat, p: Nt.Place, +b: Word(8n), +s: Nt.State, +m0: Lo.Ws(), le: Gc.Le(Nat.add(k, 24n), Db.Place.a(p)), +h: Lo.Safe(k, m0, s)) -> Lo.S(k, m0, Nt.State.put(s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), k, m0, s, a, le, h)

def byte.of(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, h: @+b: Word(8n) -> Lo.P(k, m0, f(b))) -> Lo.P(k, m0, Nt.Res.byte(w, b => f(b))):
  match w:
    case None{}:
      Unit{}
    case Some{Nt.Wd.word{8n, +b}}:
      h(b)
    case Some{Nt.Wd.word{0n, _}}:
      Unit{}
    case Some{Nt.Wd.word{1n, _}}:
      Unit{}
    case Some{Nt.Wd.word{2n, _}}:
      Unit{}
    case Some{Nt.Wd.word{3n, _}}:
      Unit{}
    case Some{Nt.Wd.word{4n, _}}:
      Unit{}
    case Some{Nt.Wd.word{5n, _}}:
      Unit{}
    case Some{Nt.Wd.word{6n, _}}:
      Unit{}
    case Some{Nt.Wd.word{7n, _}}:
      Unit{}
    case Some{Nt.Wd.word{9n+_, _}}:
      Unit{}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.num{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}

def place.of(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>, f: Lo.Far(k, w), -g: Nt.Place -> Nt.Res, h: @+p: Nt.Place -> Gc.Le(Nat.add(k, 24n), Db.Place.a(p)) -> Lo.P(k, m0, g(p))) -> Lo.P(k, m0, Nt.Res.place(Nt.Wd.place(w, x), p => g(p))):
  match w x f:
    case None{} _ _:
      Unit{}
    case Some{+v} +x0 Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.adr{a}, ex) : Lo.P(k, m0, Nt.Res.place(Nt.Wd.place(Some{_}, x0), p => g(p)))
      place.num(k, m0, a, x0, le, p => g(p), h)

# FACT: a code that passes the test keeps the words
def goes(n: Nat, c: Nt.Ins, +x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +us: Sigs(), +a: Checks(us, us, gs), +fs: Flags(), +ls: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +t: Cl.T(check(c, us, fs)), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s)) -> Lo.P(k, m0, Nt.Ins.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word.if(k, m0, is.far(e, fs), Nt.State.exp(s, e, ls), i => far.exp(e, fs, k, m0, s, ls, hl, h, i), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => +o => goes(n0, d, x, gs, ag, us, a, snoc(fs, is.far(e, fs)), Nt.Wds.snoc(ls, w), s, k, m0, t, locs.snoc(k, fs, ls, is.far(e, fs), w, hl, o), h))
    case +n0 Nt.Ins.if{+o, +y, +z, +c1, +c2}:
      Lo.test(k, m0, Nt.State.test(s, o, y, z, ls), Nt.Ins.run(n0, c1, ls, s, gs), Nt.Ins.run(n0, c2, ls, s, gs), goes(n0, c1, x, gs, ag, us, a, fs, ls, s, k, m0, K.and.l(check(c1, us, fs), check(c2, us, fs), t), hl, h), goes(n0, c2, x, gs, ag, us, a, fs, ls, s, k, m0, K.and.r(check(c1, us, fs), check(c2, us, fs), t), hl, h))
    case +n0 Nt.Ins.cell{+y, +es, +d}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, y, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws =>
        Lo.made(k, m0, Nt.State.cell(s, y, ws), Lo.cell(k, m0, s, y, ws, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => +h2 => goes(n0, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s2, k, m0, t, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h2)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d}:
      +b0 = Bool.or(is.zero(b, i), is.far(b, fs))
      store.adr(is.zero(b, i), b, i, fs, k, m0, s, ls, hl, h, {==}, K.and.l(b0, check(d, us, fs), t), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +q => +o =>
        Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w =>
          Lo.state(k, m0, Nt.State.store(s, q, w), Lo.store(k, m0, s, q, w, o, h), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => +h2 => goes(n0, d, x, gs, ag, us, a, fs, ls, s2, k, m0, K.and.r(b0, check(d, us, fs), t), hl, h2))))
    case +n0 Nt.Ins.set{0n, +e, +d}:
      Lo.word.far(k, m0, Nt.State.exp(s, e, ls), far.exp(e, fs, k, m0, s, ls, hl, h, K.and.l(is.far(e, fs), check(d, us, fs), t)), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, 0n, w), gs), +w => fw =>
        goes(n0, d, x, gs, ag, us, a, fs, ls, Nt.State.set(s, 0n, w), k, m0, K.and.r(is.far(e, fs), check(d, us, fs), t), hl, Lo.set(k, m0, s, 0n, w, Inl{fw}, h)))
    case +n0 Nt.Ins.set{1n+(+i), +e, +d}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, 1n+i, w), gs), +w => goes(n0, d, x, gs, ag, us, a, fs, ls, Nt.State.set(s, 1n+i, w), k, m0, t, hl, Lo.set(k, m0, s, 1n+i, w, Inr{K.le.of_zero(i)}, h)))
    case +n0 Nt.Ins.put{+b, +y, +e, +d}:
      place.of(k, m0, Nt.State.exp(s, b, ls), Nt.State.exp(s, y, ls), far.exp(b, fs, k, m0, s, ls, hl, h, K.and.l(is.far(b, fs), check(d, us, fs), t)), p => Nt.Res.byte(Nt.State.exp(s, e, ls), v => Nt.Res.state(Nt.State.put(s, p, v), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +p => +le =>
        byte.of(k, m0, Nt.State.exp(s, e, ls), v => Nt.Res.state(Nt.State.put(s, p, v), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +v =>
          Lo.state(k, m0, Nt.State.put(s, p, v), place.far(k, p, v, s, m0, le, h), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => +h2 => goes(n0, d, x, gs, ag, us, a, fs, ls, s2, k, m0, K.and.r(is.far(b, fs), check(d, us, fs), t), hl, h2))))
    case +n0 Nt.Ins.grow{+e, +d}:
      Lo.num(k, m0, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +j =>
        Lo.made(k, m0, Nt.State.grow(s, j), Lo.grow(k, m0, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => +h2 => goes(n0, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s2, k, m0, t, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h2)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Lo.word(k, m0, Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(n0, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s, k, m0, t, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_set{b, e, d}, ls, s, gs)), t)
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_grow{e, d}, ls, s, gs)), t)
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +td = {K.and.r(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})), t) : Cl.T(check(d, us, snoc(fs, False{})))}
      calls.then(k, m0, Nt.State.exps(s, es, ls), Nt.Fun.find(gs, Nt.Fn.rt{u}), p, s, gs, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs),
        calls(Cl.has(Known(), u), sig.at(us, u), x, gs, ag, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, {==}, K.and.l(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})), t), +c => +rs => +ws => +i => +l => goes(p, c, x, gs, ag, us, a, rs, ws, s, k, m0, i, l, h)),
        +w => +s2 => +h2 => goes(1n+p, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s2, k, m0, td, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h2))
    case 0n Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), Nt.Res.more{}, +w => goes(0n, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s, k, m0, K.and.r(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})), t), locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d}:
      +td = {K.and.r(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})), t) : Cl.T(check(d, us, snoc(fs, False{})))}
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))),
        +w => goes(1n+p, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s, k, m0, td, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h),
        calls.need(k, m0, Nt.State.exps(s, es, ls), Nt.Fun.find(gs, Nt.Fn.rt{u}), p, s, gs, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs),
          calls(Cl.has(Known(), u), sig.at(us, u), x, gs, ag, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, {==}, K.and.l(is.call(us, u, es, fs), check(d, us, snoc(fs, False{})), t), +c => +rs => +ws => +i => +l => goes(p, c, x, gs, ag, us, a, rs, ws, s, k, m0, i, l, h)),
          +w => +s2 => +h2 => goes(1n+p, d, x, gs, ag, us, a, snoc(fs, False{}), Nt.Wds.snoc(ls, w), s2, k, m0, td, locs.snoc(k, fs, ls, False{}, w, hl, Unit{}), h2)))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.rt{+u}, +es}:
      calls(Cl.has(Known(), u), sig.at(us, u), x, gs, ag, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, {==}, t, +c => +rs => +ws => +i => +l => goes(p, c, x, gs, ag, us, a, rs, ws, s, k, m0, i, l, h))
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.def{+b, +y, +z}, +es}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.def{b, y, z}, es}, ls, s, gs)), t)
    case +n0 Nt.Ins.goto{+i, +es}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(n0, Nt.Ins.goto{i, es}, ls, s, gs)), t)
    case _ Nt.Ins.ret{+e}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, +w => h)
    case _ Nt.Ins.trap{}:
      Unit{}
