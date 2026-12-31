# roles: the labels of values, codes and blocks
# =============================================
#
# Tests like those of ../../../../Compiler/Drive/proofs/prog_homes.bend: whether each label that a value or a code can give to a value is in the list bk. A
# label that a code only compares does not count. Base: bk has the labels that a step makes itself.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Drive/proofs/rel.bend as R
import ../../../../Compiler/Drive/proofs/val_kit.bend as K
import ../../../../Shared/proofs/kit.bend as N
import ../names.bend as Nm

def Ks() -> Data:
  List<&2, List<&2, Word(8n)>>

def mem(ks: Ks(), +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), mem(rest, k))

def mems(js: Ks(), +ks: Ks()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.and(mem(ks, j), mems(rest, ks))

# the labels that a step makes itself: those of Labels.known. The names of two quantities are the last ones: Code.unpair binds them
def Need() -> Ks():
  Nm.Labels.known()

def Base(+ks: Ks()) -> Data:
  R.True(mems(Need(), ks))

# the name i of the list
def need.at(js: Ks(), i: Nat, +k: List<&2, Word(8n)>, +ks: Ks(), e: {List.get(&2, List<&2, Word(8n)>, js, i) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, +h: R.True(mems(js, ks))) -> R.True(mem(ks, k)):
  match js i e:
    case Nil{} _ e:
      N.none.some(List<&2, Word(8n)>, R.True(mem(ks, k)), k, e)
    case Con{+j, +rest} 0n +e:
      %N.some.inj(List<&2, Word(8n)>, j, k, e) : R.True(mem(ks, _))
      K.and.l(mem(ks, j), mems(rest, ks), h)
    case Con{+j, +rest} 1n+p e:
      need.at(rest, p, k, ks, e, K.and.r(mem(ks, j), mems(rest, ks), h))

def base.at(+i: Nat, +k: List<&2, Word(8n)>, +ks: Ks(), e: {List.get(&2, List<&2, Word(8n)>, Need(), i) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h: Base(ks)) -> R.True(mem(ks, k)):
  need.at(Need(), i, k, ks, e, h)

def flag.in(dead: Bool, +ks: Ks(), h: Base(ks)) -> R.True(mem(ks, Cd.Name.quan(dead))):
  match dead:
    case False{}:
      base.at(16n, Cd.Name.quan(False{}), ks, {==}, h)
    case True{}:
      base.at(17n, Cd.Name.quan(True{}), ks, {==}, h)

# no function has a label
def Fn.in(-f: Nt.Fn, -bk: Ks()) -> Bool:
  True{}

def Val.has(v: Fl.Val, +bk: Ks()) -> Bool:
  match v:
    case Fl.Val.tup{_, a, b}:
      Bool.and(Val.has(a, bk), Val.has(b, bk))
    case Fl.Val.lab{+k}:
      mem(bk, k)
    case Fl.Val.odd{+k}:
      mem(bk, k)
    case Fl.Val.ctor{+k, vs}:
      Bool.and(mem(bk, k), Val.has(vs, bk))
    case Fl.Val.fun{_, vs}:
      Val.has(vs, bk)
    case Fl.Val.exp{_, vs}:
      Val.has(vs, bk)
    case Fl.Val.con{a, b}:
      Bool.and(Val.has(a, bk), Val.has(b, bk))
    case _:
      True{}

def Atom.has(a: Fl.Atom, +bk: Ks()) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.has(v, bk)

def Atoms.has(as: List<&2, Fl.Atom>, +bk: Ks()) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.has(a, bk), Atoms.has(rest, bk))

def Op.has(o: Fl.Op, +bk: Ks()) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.has(a, bk), Atom.has(b, bk))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.has(a, bk), Atom.has(b, bk))
    case Fl.Op.ctor{+k, as}:
      Bool.and(mem(bk, k), Atoms.has(as, bk))
    case Fl.Op.fun{_, as}:
      Atoms.has(as, bk)
    case Fl.Op.exp{_, as}:
      Atoms.has(as, bk)
    case Fl.Op.prim{_, _, _}:
      True{}
    case Fl.Op.pick{_, _, _, x, y}:
      Bool.and(Atom.has(x, bk), Atom.has(y, bk))
    case Fl.Op.whole{x}:
      Atom.has(x, bk)

def Code.has(c: Fl.Code, +bk: Ks()) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.has(o, bk), Code.has(d, bk))
    case Fl.Code.push{_, as, d}:
      Bool.and(Atoms.has(as, bk), Code.has(d, bk))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Code.has(m, bk)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.has(a, bk), Code.has(d, bk))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Bool.and(Code.has(o, bk), Code.has(m, bk))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Code.has(m, bk)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Code.has(m, bk)))
    case Fl.Code.test{_, _, _, h, m}:
      Bool.and(Code.has(h, bk), Code.has(m, bk))
    case Fl.Code.len{a, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Code.has(m, bk)))
    case Fl.Code.at{a, _, _, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Code.has(h, bk), Code.has(m, bk)))
    case Fl.Code.put{a, _, _, x, h, m}:
      Bool.and(Atom.has(a, bk), Bool.and(Atom.has(x, bk), Bool.and(Code.has(h, bk), Code.has(m, bk))))
    case Fl.Code.ret{a}:
      Atom.has(a, bk)
    case Fl.Code.eval{a}:
      Atom.has(a, bk)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.has(f, bk), Atom.has(x, bk))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.has(f, bk), Atom.has(p, bk))
    case Fl.Code.jump{_, as}:
      Atoms.has(as, bk)
    case Fl.Code.min{a, b}:
      Bool.and(Atom.has(a, bk), Atom.has(b, bk))
    case Fl.Code.stuck{}:
      True{}

def Frames.has(fs: List<&2, Fl.Frame>, +bk: Ks()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fl.Frame{_, vs}, rest}:
      Bool.and((Val.has(vs, bk)), Frames.has(rest, bk))

def Blocks.has(bs: List<&2, Fl.Block>, +bk: Ks()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.and(Code.has(c, bk), Blocks.has(rest, bk))

def State.has(s: Fl.State, +bk: Ks()) -> Bool:
  match s:
    case Fl.State{c, e, fs}:
      Bool.and(Code.has(c, bk), Bool.and(Val.has(e, bk), Frames.has(fs, bk)))
