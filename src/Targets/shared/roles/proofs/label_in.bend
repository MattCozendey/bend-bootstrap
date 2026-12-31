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
def Fn.in(-f: Nt.Fn, -bk: Ks(), -ps: Base(bk)) -> Bool:
  True{}

def Val.in(v: Fl.Val, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match v:
    case Fl.Val.tup{_, a, b}:
      Bool.and(Val.in(a, bk, ps), Val.in(b, bk, ps))
    case Fl.Val.lab{+k}:
      mem(bk, k)
    case Fl.Val.odd{+k}:
      mem(bk, k)
    case Fl.Val.ctor{+k, vs}:
      Bool.and(mem(bk, k), Val.in(vs, bk, ps))
    case Fl.Val.fun{f, vs}:
      Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps))
    case Fl.Val.exp{f, vs}:
      Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps))
    case Fl.Val.con{a, b}:
      Bool.and(Val.in(a, bk, ps), Val.in(b, bk, ps))
    case _:
      True{}

def Atom.in(a: Fl.Atom, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.in(v, bk, ps)

def Atoms.in(as: List<&2, Fl.Atom>, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.in(a, bk, ps), Atoms.in(rest, bk, ps))

def Op.in(o: Fl.Op, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Op.ctor{+k, as}:
      Bool.and(mem(bk, k), Atoms.in(as, bk, ps))
    case Fl.Op.fun{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Op.exp{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Op.prim{_, _, _}:
      True{}
    case Fl.Op.pick{_, _, _, x, y}:
      Bool.and(Atom.in(x, bk, ps), Atom.in(y, bk, ps))
    case Fl.Op.whole{x}:
      Atom.in(x, bk, ps)

def Code.in(c: Fl.Code, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.in(o, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.push{f, as, d}:
      Bool.and(Fn.in(f, bk, ps), Bool.and(Atoms.in(as, bk, ps), Code.in(d, bk, ps)))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Bool.and(Code.in(o, bk, ps), Code.in(m, bk, ps))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.test{_, _, _, h, m}:
      Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps))
    case Fl.Code.len{a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.at{a, _, _, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.put{a, _, _, x, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Atom.in(x, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps))))
    case Fl.Code.ret{a}:
      Atom.in(a, bk, ps)
    case Fl.Code.eval{a}:
      Atom.in(a, bk, ps)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.in(f, bk, ps), Atom.in(x, bk, ps))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.in(f, bk, ps), Atom.in(p, bk, ps))
    case Fl.Code.jump{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Code.min{a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Code.stuck{}:
      True{}

def Frames.in(fs: List<&2, Fl.Frame>, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fl.Frame{f, vs}, rest}:
      Bool.and(Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps)), Frames.in(rest, bk, ps))

def Blocks.in(bs: List<&2, Fl.Block>, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.and(Code.in(c, bk, ps), Blocks.in(rest, bk, ps))

def State.in(s: Fl.State, +bk: Ks(), +ps: Base(bk)) -> Bool:
  match s:
    case Fl.State{c, e, fs}:
      Bool.and(Code.in(c, bk, ps), Bool.and(Val.in(e, bk, ps), Frames.in(fs, bk, ps)))
