# selection: a byte of the output
# ===============================
#
# Rt.output takes the word of a byte as it is, and calls Rt.byte for any other value.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./ctor_open.bend as Co
import ./byte.bend as Bt
import ../../../Shared/proofs/split.bend as By

# Words
# -----

# the term of a word is read back
def word.back(n: Nat, w: Word(n)) -> {Pg.Program.unword(n, Pg.Program.word(n, w)) == Some{w} : Maybe<&2, Word(n)>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Maybe<&2, Word(p)>, Maybe<&2, Word(1n+p)>, m => Pg.Program.unword.con(p, True{}, Some{True{}}, m), Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, word.back(p, t))
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Maybe<&2, Word(p)>, Maybe<&2, Word(1n+p)>, m => Pg.Program.unword.con(p, True{}, Some{False{}}, m), Pg.Program.unword(p, Pg.Program.word(p, t)), Some{t}, word.back(p, t))

# the word w is the byte that v is
def Is.byte(+v: Fl.Val, +w: Nt.Wd) -> Data:
  Hp.Ex(Word(8n), b => Gc.And({w == Nt.Wd.word{8n, b} : Nt.Wd}, {Ds.Val.byte(v) == Some{b} : Maybe<&2, Word(8n)>}))

def num.byte(v: Fl.Val, +j: Sv.Ad, yes: {Fl.Val.is_num(Nt.Num.word{8n}, v) == True{} : Bool}) -> Is.byte(v, Sv.Val.word(v, j)):
  match v:
    case Fl.Val.lab{_}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.rfl{}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.opq{}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.ctor{_, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.nat{0n}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff(Is.byte(Fl.Val.nat{1n+c0}, Sv.Val.word(Fl.Val.nat{1n+c0}, j)), yes)
    case Fl.Val.u32{U32{_}}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.odd{_}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.fun{_, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.exp{_, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.nil{}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.con{_, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{0n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{1n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{2n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{3n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{4n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{5n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{6n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{7n, _}:
      K.ff(Is.byte(v, Sv.Val.word(v, j)), yes)
    case Fl.Val.word{8n, +c1}:
      (c1, ({==}, word.back(8n, c1)))
    case Fl.Val.word{9n+(+c0), +c1}:
      K.ff(Is.byte(Fl.Val.word{9n+c0, c1}, Sv.Val.word(Fl.Val.word{9n+c0, c1}, j)), yes)

# The instruction
# ---------------

def Byte.ins(d: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d}

# d goes on with the byte b in a new local; without a byte the turn has no result
def Then(b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +r: Nt.Res) -> Data:
  match b:
    case Some{w}:
      {r == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, w}), h) : Nt.Res}
    case None{}:
      {r == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}

def Goes(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ds.Byte.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And(Ds.Here.keeps(h, m, a, k), Then(Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), r))))

# the code after Rt.byte, whose run is r1
def Next(+x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.need(r1, w => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

# LEMMA: the local 5 has the word w of the value v: the code d gets the byte that v is
def goes(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: Nat, +past: Ds.Here.past(h, a), +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w),
  +ev: {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(x, h, a, k, n, d, ls, v, Rf.Runs(x, n, Byte.ins(d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +hj = {(%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds) : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  By.bool.of(Fl.Val.is_num(Nt.Num.word{8n}, v), yes => @+test: {Nt.State.test(Ss.Here.state(h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls) == Some{yes} : Maybe<&2, Bool>} -> Goes(x, h, a, k, n, d, ls, v, Rf.Runs(x, n, Byte.ins(d), ls, h)), +num => +test => (+w2 = Sv.Val.word(v, j); {\{Tuple: +b => \{Tuple: +ew2 => eb => \{Tuple: +m => \{Tuple: +eh => keeps => Inr{(m, (keeps, (%Equal.sym(Maybe<&2, Word(8n)>, Ds.Val.byte(v), Some{b}, eb) : Then(_, x, n, d, ls, Ds.Here.with(h, m), Rf.Runs(x, n, Byte.ins(d), ls, h)); %Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {Rf.Runs(x, n, Byte.ins(d), ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, b}), _) : Nt.Res}; %ew2 : {Rf.Runs(x, n, Byte.ins(d), ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, _), h) : Nt.Res}; Sr.run.fix.has(n, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w2, test, ej) : Then(Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), Rf.Runs(x, n, Byte.ins(d), ls, h)))))}; \{}}; \{}}; \{}}; \{}} : @one2: Is.byte(v, w2) -> @s2: Hp.Ex(List<&2, Nt.Wd>, m2 => Gc.And({Ds.Here.with(h, m2) == h : Ss.Here}, Ds.Here.keeps(h, m2, a, k))) -> Goes(x, h, a, k, n, d, ls, v, Rf.Runs(x, n, Byte.ins(d), ls, h))}(num.byte(v, j, num), Co.with.self(x, h, live, a, k))), +num => +test => By.nat(n, n2 => Goes(x, h, a, k, n2, d, ls, v, Rf.Runs(x, n2, Byte.ins(d), ls, h)), Inl{(Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls), u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, u), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}, +p => (+r1 = Ss.Helper.run(x, p, Rt.Rt.byte(), [Sv.Val.word(v, j)], h); +one = Sr.run.fix.call(p, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, Ss.Here.state(h), Ss.Fix.fs(x), [Sv.Val.word(v, j)], r1, test, Rk.exps.con(h, Rt.L(5n), Nil{}, ls, Sv.Val.word(v, j), Nil{}, ej, Rk.exps.nil(h, ls)), {==}); %Equal.sym(Nt.Res, Rf.Runs(x, 1n+p, Byte.ins(d), ls, h), Next(x, 1n+p, d, ls, r1), one) : Goes(x, h, a, k, 1n+p, d, ls, v, _); {\{Inl: \{Tuple: e => lt => (%Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(x, h, a, k, 1n+p, d, ls, v, Next(x, 1n+p, d, ls, _)); Inl{({==}, lt)}); \{}}; \{Inr: \{Tuple: +m3 => \{Tuple: +e => keeps2 => (%Equal.sym(Nt.Res, r1, Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), Ss.Here.state(Ds.Here.with(h, m3))}, e) : Goes(x, h, a, k, 1n+p, d, ls, v, Next(x, 1n+p, d, ls, _)); Inr{(m3, (keeps2, By.maybe(Word(8n), Ds.Val.byte(v), b2 => Then(b2, x, 1n+p, d, ls, Ds.Here.with(h, m3), Next(x, 1n+p, d, ls, Nt.Res.ret{Ds.Byte.word(b2), Ss.Here.state(Ds.Here.with(h, m3))})), {==}, +w3 => Sr.need.some(Nt.Wd.word{8n, w3}, Ss.Here.state(Ds.Here.with(h, m3)), v2 => s22 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v2), s22, Ss.Fix.fs(x)), {==}))))}); \{}}; \{}}; \{}}} : @s3: Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), p, r1), Hp.Ex(List<&2, Nt.Wd>, m4 => Gc.And({r1 == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), Ss.Here.state(Ds.Here.with(h, m4))} : Nt.Res}, Ds.Here.keeps(h, m4, a, k)))) -> Goes(x, h, a, k, 1n+p, d, ls, v, Next(x, 1n+p, d, ls, r1))}(Ds.byte(x, fine, h, live, spare, v, term, good, Sv.Val.word(v, j), hj, a, past, k, p)))))(Rk.test.one(h, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), ls, Sv.Val.word(v, j), Fl.Val.is_num(Nt.Num.word{8n}, v), ej, Sv.test.num(v, Nt.Num.word{8n}, j, Nt.Wd.none{}, term)))
