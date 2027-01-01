# The numbers of a role are those of the law
# ==========================================
#
# For a program for which a role is built (Names.are_few): the law reads each number of a role as the name that the role wrote, it reads no other
# number, and no two names have one number. So for labels, and for the functions of frames.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Names/impl.bend as Nn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../label.bend as Lb
import ../../proofs/label_laws.bend as Ll
import ../../../Pair/body.bend as B
import ../../../Pair/names.bend as Pn
import ../names.bend as Nm
import ./names_spec.bend as Ns
import ./names_fine.bend as Nf
import ./call_names.bend as Cn

def Few(+p: Fs.Prog) -> Data:
  {Nm.Names.are_few(Nm.Prog.names(p)) == True{} : Bool}

# Labels
# ------

def Has(ks: List<&2, Nm.Name()>, +k: Nm.Name()) -> Data:
  match ks:
    case Nil{}:
      Empty
    case Con{j, rest}:
      Gc.Alt({j == k : Nm.Name()}, Has(rest, k))

def Found(+k: Nm.Name(), +n: U32, +all: List<&2, B.Label>) -> Data:
  {B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}

def label.at(ks: List<&2, Nm.Name()>, +all: List<&2, B.Label>, +ns: Nm.Names, +k: Nm.Name(), a: Ns.Labels.apart(ks, all, ns), h: Has(ks, k)) -> Found(k, Nm.Names.label(ns, k), all):
  match ks a h:
    case Nil{} _ e:
      Empty.absurd(Found(k, Nm.Names.label(ns, k), all), e)
    case Con{+j, +rest} Tuple{f, _} Inl{+e}:
      (%e : Found(_, Nm.Names.label(ns, _), all); f)
    case Con{+j, +rest} Tuple{_, Tuple{_, more}} Inr{x}:
      label.at(rest, all, ns, k, more, x)

def label.fine(ns: Nm.Names, +k: Nm.Name(), fine: Ns.Names.fine(ns), h: Has(Ns.Names.keys(ns), k)) -> {B.Names.label(Ns.Names.law(ns), Nm.Names.label(ns, k)) == Some{k} : Maybe<&2, Nm.Name()>}:
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      +n = {Nm.Names{ls, gs, ks, us} : Nm.Names}
      label.at(ks, Ns.Labels.of(ks, n), n, k, fine, h)

def few.labels(ns: Nm.Names, h: {Nm.Names.are_few(ns) == True{} : Bool}) -> Ns.Names.few(ns):
  match ns h:
    case Nm.Names{+ls, +gs, _, +fs} e:
      Cn.lt.fits(List.length(&2, Nm.Name(), Lb.Labels.others(ls)), K.and.l(Nm.Labels.are_few(ls), Nm.Labels.are_few(gs) && Nm.Fns.are_small(fs), e))

# FACT: the law reads the number of the label k as k
def label.to(+p: Fs.Prog, +few: Few(p), +k: Nm.Name(), +h: Has(Ns.Names.keys(Nm.Prog.names(p)), k)) -> {B.Names.label(Pn.Prog.names(p), Nm.Names.label(Nm.Prog.names(p), k)) == Some{k} : Maybe<&2, Nm.Name()>}:
  label.fine(Nm.Prog.names(p), k, Ns.names.fine(p, few.labels(Nm.Prog.names(p), few)), h)

# the label k is one of ks, and n is its number
def Label.is(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +k: Nm.Name(), +n: U32) -> Data:
  Gc.And(Has(ks, k), {Nm.Names.label(ns, k) == n : U32})

def label.more(+j: Nm.Name(), +rest: List<&2, Nm.Name()>, +ns: Nm.Names, +k: Nm.Name(), +n: U32, h: Label.is(rest, ns, k, n)) -> Label.is(Con{j, rest}, ns, k, n):
  (has, e) = h
  (Inr{has}, e)

def label.if(b: Bool, +j: Nm.Name(), +rest: List<&2, Nm.Name()>, +ns: Nm.Names, +k: Nm.Name(), +n: U32, +e: {U32.is_eq(Nm.Names.label(ns, j), n) == b : Bool}, ih: @x: Found(k, n, Ns.Labels.of(rest, ns)) -> Label.is(rest, ns, k, n),
  h: {Bool.pick(Maybe<&2, Nm.Name()>, b, Some{j}, B.Labels.find(Ns.Labels.of(rest, ns), n)) == Some{k} : Maybe<&2, Nm.Name()>}) -> Label.is(Con{j, rest}, ns, k, n):
  match b:
    case True{}:
      +same = {K.some.inj(Nm.Name(), j, k, h) : {j == k : Nm.Name()}}
      (Inl{same}, (%same : {Nm.Names.label(ns, _) == n : U32}; No.eq.of(Nm.Names.label(ns, j), n, e)))
    case False{}:
      label.more(j, rest, ns, k, n, ih(h))

def label.back(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +k: Nm.Name(), +n: U32, h: Found(k, n, Ns.Labels.of(ks, ns))) -> Label.is(ks, ns, k, n):
  match ks:
    case Nil{}:
      K.none.some(Nm.Name(), Label.is(Nil{}, ns, k, n), k, h)
    case Con{+j, +rest}:
      label.if(U32.is_eq(Nm.Names.label(ns, j), n), j, rest, ns, k, n, {==}, x => label.back(rest, ns, k, n, x), h)

# FACT: it reads no other number as a label
def label.from(ns: Nm.Names, +k: Nm.Name(), +n: U32, h: {B.Names.label(Ns.Names.law(ns), n) == Some{k} : Maybe<&2, Nm.Name()>}) -> Label.is(Ns.Names.keys(ns), ns, k, n):
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      label.back(ks, Nm.Names{ls, gs, ks, us}, k, n, h)

# FACT: two labels with one number are one
def label.one(+p: Fs.Prog, +few: Few(p), +j: Nm.Name(), +k: Nm.Name(), +hj: Has(Ns.Names.keys(Nm.Prog.names(p)), j), +hk: Has(Ns.Names.keys(Nm.Prog.names(p)), k), +e: {Nm.Names.label(Nm.Prog.names(p), j) == Nm.Names.label(Nm.Prog.names(p), k) : U32}) -> {j == k : Nm.Name()}:
  +r = B.Names.label(Pn.Prog.names(p), Nm.Names.label(Nm.Prog.names(p), k))
  K.some.inj(Nm.Name(), j, k, Equal.trans(Maybe<&2, Nm.Name()>, Some{j}, r, Some{k}, Equal.sym(Maybe<&2, Nm.Name()>, r, Some{j}, (%e : {B.Names.label(Pn.Prog.names(p), _) == Some{j} : Maybe<&2, Nm.Name()>}; label.to(p, few, j, hj))), label.to(p, few, k, hk)))

# Frames
# ------

def Names.frames(ns: Nm.Names) -> List<&2, Nt.Fn>:
  match ns:
    case Nm.Names{_, _, _, fs}:
      fs

def frame.seen(n: Nm.Seen, +f: Nt.Fn, few: Cn.Names.few(Nm.Names.of(n)), small: Cn.Names.small(Nm.Names.of(n)), i: Cn.Seen.in(n), h: Cn.Has(Names.frames(Nm.Names.of(n)), f)) -> {B.Names.fn(Ns.Names.law(Nm.Names.of(n)), Nm.Names.frame(Nm.Names.of(n), f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  match n few small i h:
    case Nm.Seen{+ls, +gs, +fs} +few1 +small1 +i1 +h1:
      Cn.find.at(gs, Lb.Labels.more(Unit, ls, Lb.Labels.none()), Nm.Keys.names(ls, Nil{}), fs, f, few1, i1, small1, h1, Cn.has.at(fs, gs, f, i1, small1, h1))

# FACT: the law reads the number of the frame f as f
def frame.to(+p: Fs.Prog, +few: Few(p), +f: Nt.Fn, +h: Cn.Has(Names.frames(Nm.Prog.names(p)), f)) -> {B.Names.fn(Pn.Prog.names(p), Nm.Names.frame(Nm.Prog.names(p), f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  +n0 = {Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Nn.Trie.empty{}), Nn.Trie.empty{}, Nil{}} : Nm.Seen}
  frame.seen(Nm.Seen.blocks(Fs.Prog.blocks(p), n0), f, Cn.names.few(Nm.Prog.names(p), few), Cn.names.small(Nm.Prog.names(p), few), Cn.seen.blocks(Fs.Prog.blocks(p), n0, Unit{}), h)

def Frame.is(fs: List<&2, Nt.Fn>, +ns: Nm.Names, +f: Nt.Fn, +n: U32) -> Data:
  Gc.And(Cn.Has(fs, f), {Nm.Names.frame(ns, f) == n : U32})

def frame.more(+g: Nt.Fn, +rest: List<&2, Nt.Fn>, +ns: Nm.Names, +f: Nt.Fn, +n: U32, h: Frame.is(rest, ns, f, n)) -> Frame.is(Con{g, rest}, ns, f, n):
  (has, e) = h
  (Inr{has}, e)

def frame.if(b: Bool, +g: Nt.Fn, +rest: List<&2, Nt.Fn>, +ns: Nm.Names, +f: Nt.Fn, +n: U32, +e: {U32.is_eq(Nm.Names.frame(ns, g), n) == b : Bool}, ih: @x: {B.Funcs.find(Ns.Funcs.of(rest, ns), n) == Some{f} : Maybe<&2, Nt.Fn>} -> Frame.is(rest, ns, f, n),
  h: {Bool.pick(Maybe<&2, Nt.Fn>, b, Some{g}, B.Funcs.find(Ns.Funcs.of(rest, ns), n)) == Some{f} : Maybe<&2, Nt.Fn>}) -> Frame.is(Con{g, rest}, ns, f, n):
  match b:
    case True{}:
      +same = {K.some.inj(Nt.Fn, g, f, h) : {g == f : Nt.Fn}}
      (Inl{same}, (%same : {Nm.Names.frame(ns, _) == n : U32}; No.eq.of(Nm.Names.frame(ns, g), n, e)))
    case False{}:
      frame.more(g, rest, ns, f, n, ih(h))

def frame.back(fs: List<&2, Nt.Fn>, +ns: Nm.Names, +f: Nt.Fn, +n: U32, h: {B.Funcs.find(Ns.Funcs.of(fs, ns), n) == Some{f} : Maybe<&2, Nt.Fn>}) -> Frame.is(fs, ns, f, n):
  match fs:
    case Nil{}:
      K.none.some(Nt.Fn, Frame.is(Nil{}, ns, f, n), f, h)
    case Con{+g, +rest}:
      frame.if(U32.is_eq(Nm.Names.frame(ns, g), n), g, rest, ns, f, n, {==}, x => frame.back(rest, ns, f, n, x), h)

# FACT: it reads no other number as a function
def frame.from(ns: Nm.Names, +f: Nt.Fn, +n: U32, h: {B.Names.fn(Ns.Names.law(ns), n) == Some{f} : Maybe<&2, Nt.Fn>}) -> Frame.is(Names.frames(ns), ns, f, n):
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      frame.back(us, Nm.Names{ls, gs, ks, us}, f, n, h)

# FACT: two frames with one number are one
def frame.one(+p: Fs.Prog, +few: Few(p), +f: Nt.Fn, +g: Nt.Fn, +hf: Cn.Has(Names.frames(Nm.Prog.names(p)), f), +hg: Cn.Has(Names.frames(Nm.Prog.names(p)), g), +e: {Nm.Names.frame(Nm.Prog.names(p), f) == Nm.Names.frame(Nm.Prog.names(p), g) : U32}) -> {f == g : Nt.Fn}:
  +r = B.Names.fn(Pn.Prog.names(p), Nm.Names.frame(Nm.Prog.names(p), g))
  K.some.inj(Nt.Fn, f, g, Equal.trans(Maybe<&2, Nt.Fn>, Some{f}, r, Some{g}, Equal.sym(Maybe<&2, Nt.Fn>, r, Some{f}, (%e : {B.Names.fn(Pn.Prog.names(p), _) == Some{f} : Maybe<&2, Nt.Fn>}; frame.to(p, few, f, hf))), frame.to(p, few, g, hg)))
