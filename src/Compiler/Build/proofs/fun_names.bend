# The homes that the parts of a function name
# ===========================================

import Base
import ../../Native/impl.bend as Nt
import ../program.bend as Bp
import ../../../Shared/proofs/kit.bend as K1

def Name() -> Data:
  List<&2, Word(8n)>

# Names
# -----

def Fn.is(f: Nt.Fn, +s: Nt.Side, +k: Name()) -> Bool:
  Nt.Home.is_eq(Bp.Fn.home(f), Nt.Home.def{s, k})

def Wd.has(w: Nt.Wd, +s: Nt.Side, +k: Name()) -> Bool:
  match w:
    case Nt.Wd.fun{f}:
      Fn.is(f, s, k)
    case Nt.Wd.exp{f}:
      Fn.is(f, s, k)
    case Nt.Wd.hdr{_, f}:
      Fn.is(f, s, k)
    case _:
      False{}

def Exp.has(e: Nt.Exp, +s: Nt.Side, +k: Name()) -> Bool:
  match e:
    case Nt.Exp.imm{w}:
      Wd.has(w, s, k)
    case Nt.Exp.if{_, _, _, a, b}:
      Bool.or(Exp.has(a, s, k), Exp.has(b, s, k))
    case _:
      False{}

def Exps.has(es: List<&2, Nt.Exp>, +s: Nt.Side, +k: Name()) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Bool.or(Exp.has(e, s, k), Exps.has(rest, s, k))

# Select writes no others: it has no code with bytes, registers or pages
def Ins.has(c: Nt.Ins, +s: Nt.Side, +k: Name()) -> Bool:
  match c:
    case Nt.Ins.let{e, c2}:
      Bool.or(Exp.has(e, s, k), Ins.has(c2, s, k))
    case Nt.Ins.if{_, x, _, h, m}:
      Bool.or(Exp.has(x, s, k), Bool.or(Ins.has(h, s, k), Ins.has(m, s, k)))
    case Nt.Ins.cell{_, es, c2}:
      Bool.or(Exps.has(es, s, k), Ins.has(c2, s, k))
    case Nt.Ins.call{_, es, c2}:
      Bool.or(Exps.has(es, s, k), Ins.has(c2, s, k))
    case Nt.Ins.fix{_, _, _, _, _, es, c2}:
      Bool.or(Exps.has(es, s, k), Ins.has(c2, s, k))
    case Nt.Ins.jump{f, es}:
      Bool.or(Fn.is(f, s, k), Exps.has(es, s, k))
    case Nt.Ins.goto{_, es}:
      Exps.has(es, s, k)
    case _:
      False{}

def Fun.has(f: Nt.Fun, +s: Nt.Side, +k: Name()) -> Bool:
  match f:
    case Nt.Fun{_, _, c}:
      Ins.has(c, s, k)

def Funs.has(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name()) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Fun.has(f, s, k), Funs.has(rest, s, k))

def Fun.is(f: Nt.Fun, +s: Nt.Side, +k: Name()) -> Bool:
  match f:
    case Nt.Fun{f0, _, _}:
      Fn.is(f0, s, k)

# no function of fs is one of the def k
def Funs.apart(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      K1.P2(K1.No(Fun.is(f, s, k)), Funs.apart(rest, s, k))
