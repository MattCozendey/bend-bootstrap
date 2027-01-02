# Build: Select names each function that a block names
# ====================================================
#
# For blocks whose constants have no cell (walk_bare.bend): the homes of their codes
# (../program.bend) are homes that their functions of Native name.

import Base
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Select/proofs/array_call.bend as Ac
import ../program.bend as Bp
import ./walk_bare.bend as B
import ../../Flow/spec.bend as Fs
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo
import ../../Native/proofs/same.bend as Sam
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2
import ../../Wasm/Flat/proofs/terms.bend as Te3
import ../../Drive/proofs/terms.bend as Te4

# Names in Flow
# -------------

def has.def(h: Fl.Code, m: Fl.Code, r: List<&2, Nt.Home>, s: Nt.Side, k: List<&2, Word(8n)>) -> Bool:
  Bp.Homes.has(Te4.homes.homes(h, m, r), Nt.Home.def{s, k})

def has.homes(c: Fl.Code, r: List<&2, Nt.Home>, s: Nt.Side, k: List<&2, Word(8n)>) -> Bool:
  Bp.Homes.has(Bp.Code.homes(c, r), Nt.Home.def{s, k})

def has.exp(env: Sl.Env, a: Fl.Atom, s: Nt.Side, k: Fun.Name()) -> Bool:
  Fun.Exp.has(Sl.Atom.exp(env, a), s, k)

def Atom.has(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      False{}
    case Fl.Atom.imm{v}:
      Fun.Wd.has(Sl.Wd.of(v), s, k)

def Atoms.has(as: List<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{a, rest}:
      Bool.or(Atom.has(a, s, k), Atoms.has(rest, s, k))

def Op.has(o: Fl.Op, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.or(Atom.has(a, s, k), Atom.has(b, s, k))
    case Fl.Op.con{a, b}:
      Bool.or(Atom.has(a, s, k), Atom.has(b, s, k))
    case Fl.Op.ctor{_, as}:
      Atoms.has(as, s, k)
    case Fl.Op.fun{f, as}:
      Bool.or(Fun.Fn.is(f, s, k), Atoms.has(as, s, k))
    case Fl.Op.exp{f, as}:
      Bool.or(Fun.Fn.is(f, s, k), Atoms.has(as, s, k))
    case Fl.Op.prim{_, _, _}:
      False{}
    case Fl.Op.pick{_, _, _, x, y}:
      Bool.or(Atom.has(x, s, k), Atom.has(y, s, k))
    case Fl.Op.whole{x}:
      Atom.has(x, s, k)

def Code.has(c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.or(Op.has(o, s, k), Code.has(d, s, k))
    case Fl.Code.push{f, as, d}:
      Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(d, s, k)))
    case Fl.Code.open{a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.split{_, a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.unpair{a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.pair{_, a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.data{a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.rfl{a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.mat{a, _, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)))
    case Fl.Code.norm{a, d}:
      Bool.or(Atom.has(a, s, k), Code.has(d, s, k))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Bool.or(Code.has(o, s, k), Code.has(m, s, k))))
    case Fl.Code.more{a, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)))
    case Fl.Code.num{_, a, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)))
    case Fl.Code.test{_, _, _, h, m}:
      Bool.or(Code.has(h, s, k), Code.has(m, s, k))
    case Fl.Code.len{a, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)))
    case Fl.Code.at{a, _, _, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)))
    case Fl.Code.put{a, _, _, v, h, m}:
      Bool.or(Atom.has(a, s, k), Bool.or(Atom.has(v, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k))))
    case Fl.Code.ret{a}:
      Atom.has(a, s, k)
    case Fl.Code.eval{a}:
      Atom.has(a, s, k)
    case Fl.Code.app{_, f, x}:
      Bool.or(Atom.has(f, s, k), Atom.has(x, s, k))
    case Fl.Code.apply{_, f, p}:
      Bool.or(Atom.has(f, s, k), Atom.has(p, s, k))
    case Fl.Code.jump{f, as}:
      Bool.or(Fun.Fn.is(f, s, k), Atoms.has(as, s, k))
    case Fl.Code.min{a, b}:
      Bool.or(Atom.has(a, s, k), Atom.has(b, s, k))
    case Fl.Code.stuck{}:
      False{}

def or.has(h: Fl.Code, +s: Nt.Side, +k: Fun.Name(), m: Fl.Code) -> Bool:
  Bool.or(Code.has(h, s, k), Code.has(m, s, k))


def Blocks.has(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.or(Code.has(c, s, k), Blocks.has(rest, s, k))

# The homes of a code
# -------------------

def nil.of(vs: Fl.Val, e: K1.Yes(Fl.Val.is_nil(vs))) -> {vs == Fl.Val.nil{} : Fl.Val}:
  match vs:
    case Fl.Val.lab{_}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.rfl{}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.opq{}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.tup{_, _, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.ctor{_, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.nat{_}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.u32{_}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.word{_, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.odd{_}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.fun{_, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.exp{_, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      K1.ff({vs == Fl.Val.nil{} : Fl.Val}, e)

# what p has is in a, or in q; and what q has is in b, or in r
def two(-p: Bool, +a: Bool, -q: Bool, +b: Bool, +r: Bool, e: {p == Bool.or(a, q) : Bool}, f: {q == Bool.or(b, r) : Bool}) -> {p == Bool.or(Bool.or(a, b), r) : Bool}:
  %By.bool(a, a2 => {Bool.or(a2, Bool.or(b, r)) == Bool.or(Bool.or(a2, b), r) : Bool}, {==}, {==}) : {p == _ : Bool}
  %f : {p == Bool.or(a, _) : Bool}
  e

def atom.homes(a: Fl.Atom, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), b0: K1.Yes(B.Atom.is_bare(a))) -> {Bp.Homes.has(Bp.Atom.homes(a, r), Nt.Home.def{s, k}) == Bool.or(Atom.has(a, s, k), Te2.has.def(r, s, k)) : Bool}:
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      match v:
        case Fl.Val.tup{_, _, _}:
          K1.ff({Bp.Homes.has(Bp.Val.homes(v, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(v), s, k), Te2.has.def(r, s, k)) : Bool}, b0)
        case Fl.Val.con{_, _}:
          K1.ff({Bp.Homes.has(Bp.Val.homes(v, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(v), s, k), Te2.has.def(r, s, k)) : Bool}, b0)
        case Fl.Val.ctor{+a2, +vs}:
          %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.ctor{a2, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.ctor{a2, _}), s, k), Te2.has.def(r, s, k)) : Bool}
          {==}
        case Fl.Val.fun{+a2, +vs}:
          %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.fun{a2, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.fun{a2, _}), s, k), Te2.has.def(r, s, k)) : Bool}
          {==}
        case Fl.Val.exp{+a2, +vs}:
          %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.exp{a2, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.exp{a2, _}), s, k), Te2.has.def(r, s, k)) : Bool}
          {==}
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}

def atoms.homes(as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: K1.Yes(B.Atoms.are_bare(as))) -> {Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}) == Bool.or(Atoms.has(as, s, k), Te2.has.def(r, s, k)) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +t1 = Bp.Atoms.homes(rest, r)
      two(Bp.Homes.has(Bp.Atom.homes(a, t1), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(t1, Nt.Home.def{s, k}), Atoms.has(rest, s, k), Te2.has.def(r, s, k), atom.homes(a, t1, s, k, K1.and.l(B.Atom.is_bare(a), B.Atoms.are_bare(rest), b0)), atoms.homes(rest, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atoms.are_bare(rest), b0)))

def op.homes(o: Fl.Op, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: K1.Yes(B.Op.is_bare(o))) -> {Bp.Homes.has(Bp.Op.homes(o, r), Nt.Home.def{s, k}) == Bool.or(Op.has(o, s, k), Te2.has.def(r, s, k)) : Bool}:
  match o:
    case Fl.Op.tup{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Atom.homes(b, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Op.con{+a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Atom.homes(b, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Op.ctor{_, +as}:
      atoms.homes(as, r, s, k, b0)
    case Fl.Op.fun{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Te2.has.def(r, s, k), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Op.exp{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Te2.has.def(r, s, k), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Op.prim{_, _, _}:
      {==}
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      +xy = {K1.and.r(B.and.is_bare2(a, b), B.and.is_bare2(x, y), b0) : K1.Yes(B.and.is_bare2(x, y))}
      two(Bp.Homes.has(Bp.Atom.homes(x, Bp.Atom.homes(y, r)), Nt.Home.def{s, k}), Atom.has(x, s, k), Bp.Homes.has(Bp.Atom.homes(y, r), Nt.Home.def{s, k}), Atom.has(y, s, k), Te2.has.def(r, s, k), atom.homes(x, Bp.Atom.homes(y, r), s, k, K1.and.l(B.Atom.is_bare(x), B.Atom.is_bare(y), xy)), atom.homes(y, r, s, k, K1.and.r(B.Atom.is_bare(x), B.Atom.is_bare(y), xy)))
    case Fl.Op.whole{+x}:
      atom.homes(x, r, s, k, b0)

def code.homes(c: Fl.Code, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: K1.Yes(B.Code.is_bare(c))) -> {has.homes(c, r, s, k) == Bool.or(Code.has(c, s, k), Te2.has.def(r, s, k)) : Bool}:
  match c:
    case Fl.Code.op{+o, +d}:
      two(Bp.Homes.has(Bp.Op.homes(o, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Op.has(o, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), op.homes(o, Bp.Code.homes(d, r), s, k, K1.and.l(B.Op.is_bare(o), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Op.is_bare(o), B.Code.is_bare(d), b0)))
    case Fl.Code.push{+f, +as, +d}:
      -t1 = Bp.Atoms.homes(as, Bp.Code.homes(d, r))
      two(Bp.Homes.has(Con{Bp.Fn.home(f), t1}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(t1, Nt.Home.def{s, k}), Bool.or(Atoms.has(as, s, k), Code.has(d, s, k)), Te2.has.def(r, s, k), {==}, two(Bp.Homes.has(t1, Nt.Home.def{s, k}), Atoms.has(as, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atoms.homes(as, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atoms.are_bare(as), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atoms.are_bare(as), B.Code.is_bare(d), b0))))
    case Fl.Code.open{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.split{_, +a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.unpair{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.pair{_, +a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.data{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.rfl{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.norm{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), has.homes(d, r, s, k), Code.has(d, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Code.homes(d, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.mat{+a, _, +h, +m}:
      +hm = {K1.and.r(B.Atom.is_bare(a), B.and.is_bare(h, m), b0) : K1.Yes(B.and.is_bare(h, m))}
      two(Bp.Homes.has(Te4.homes.homes2(a, h, m, r), Nt.Home.def{s, k}), Atom.has(a, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(a, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(a), B.and.is_bare(h, m), b0)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.more{+a, +h, +m}:
      +hm = {K1.and.r(B.Atom.is_bare(a), B.and.is_bare(h, m), b0) : K1.Yes(B.and.is_bare(h, m))}
      two(Bp.Homes.has(Te4.homes.homes2(a, h, m, r), Nt.Home.def{s, k}), Atom.has(a, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(a, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(a), B.and.is_bare(h, m), b0)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.num{_, +a, +h, +m}:
      +hm = {K1.and.r(B.Atom.is_bare(a), B.and.is_bare(h, m), b0) : K1.Yes(B.and.is_bare(h, m))}
      two(Bp.Homes.has(Te4.homes.homes2(a, h, m, r), Nt.Home.def{s, k}), Atom.has(a, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(a, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(a), B.and.is_bare(h, m), b0)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.arm{+a, _, _, +h, +o, +m}:
      -t4 = B.and.is_bare(o, m)
      -t3 = Bool.and(B.Code.is_bare(h), t4)
      +t2 = Bp.Code.homes(h, Te4.homes.homes(o, m, r))
      +hom = {K1.and.r(B.Atom.is_bare(a), t3, b0) : K1.Yes(t3)}
      +om = {K1.and.r(B.Code.is_bare(h), t4, hom) : K1.Yes(t4)}
      two(Bp.Homes.has(Bp.Atom.homes(a, t2), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(t2, Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), or.has(o, s, k, m)), Te2.has.def(r, s, k), atom.homes(a, t2, s, k, K1.and.l(B.Atom.is_bare(a), t3, b0)), two(Bp.Homes.has(t2, Nt.Home.def{s, k}), Code.has(h, s, k), has.def(o, m, r, s, k), or.has(o, s, k, m), Te2.has.def(r, s, k), code.homes(h, Te4.homes.homes(o, m, r), s, k, K1.and.l(B.Code.is_bare(h), t4, hom)), two(has.def(o, m, r, s, k), Code.has(o, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(o, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(o), B.Code.is_bare(m), om)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(o), B.Code.is_bare(m), om)))))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      +hm = {K1.and.r(B.and.is_bare2(a, b), B.and.is_bare(h, m), b0) : K1.Yes(B.and.is_bare(h, m))}
      two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm)))
    case Fl.Code.len{+a, +h, +m}:
      +t5 = K1.and.r(B.Atom.is_bare(a), B.and.is_bare(h, m), b0)
      two(Bp.Homes.has(Te4.homes.homes2(a, h, m, r), Nt.Home.def{s, k}), Atom.has(a, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(a, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(a), B.and.is_bare(h, m), b0)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), t5)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), t5))))
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      +t6 = K1.and.r(B.Atom.is_bare(i), B.and.is_bare(h, m), K1.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), B.and.is_bare(h, m)), K1.and.r(B.Atom.is_bare(a), B.and.is_bare3(n, i, h, m), b0)))
      two(Bp.Homes.has(Te4.homes.homes2(a, h, m, r), Nt.Home.def{s, k}), Atom.has(a, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(a, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(a), B.and.is_bare3(n, i, h, m), b0)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), t6)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), t6))))
    case Fl.Code.put{+a, +n, +i, +v, +h, +m}:
      -t10 = Bool.and(B.Atom.is_bare(n), B.and.is_bare3(i, v, h, m))
      +t8 = Te4.homes.homes2(v, h, m, r)
      +t7 = K1.and.r(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), B.and.is_bare(h, m)), K1.and.r(B.Atom.is_bare(n), B.and.is_bare3(i, v, h, m), K1.and.r(B.Atom.is_bare(a), t10, b0)))
      +t9 = K1.and.r(B.Atom.is_bare(v), B.and.is_bare(h, m), t7)
      two(Bp.Homes.has(Bp.Atom.homes(a, t8), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(t8, Nt.Home.def{s, k}), Bool.or(Atom.has(v, s, k), or.has(h, s, k, m)), Te2.has.def(r, s, k), atom.homes(a, t8, s, k, K1.and.l(B.Atom.is_bare(a), t10, b0)), two(Bp.Homes.has(t8, Nt.Home.def{s, k}), Atom.has(v, s, k), has.def(h, m, r, s, k), or.has(h, s, k, m), Te2.has.def(r, s, k), atom.homes(v, Te4.homes.homes(h, m, r), s, k, K1.and.l(B.Atom.is_bare(v), B.and.is_bare(h, m), t7)), two(has.def(h, m, r, s, k), Code.has(h, s, k), has.homes(m, r, s, k), Code.has(m, s, k), Te2.has.def(r, s, k), code.homes(h, Bp.Code.homes(m, r), s, k, K1.and.l(B.Code.is_bare(h), B.Code.is_bare(m), t9)), code.homes(m, r, s, k, K1.and.r(B.Code.is_bare(h), B.Code.is_bare(m), t9)))))
    case Fl.Code.ret{+a}:
      atom.homes(a, r, s, k, b0)
    case Fl.Code.eval{+a}:
      atom.homes(a, r, s, k, b0)
    case Fl.Code.app{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Atom.homes(b, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.apply{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Atom.homes(b, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.min{+a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Te2.has.def(r, s, k), atom.homes(a, Bp.Atom.homes(b, r), s, k, K1.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K1.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.jump{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Te2.has.def(r, s, k), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Code.stuck{}:
      {==}

def blocks.homes(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +b0: K1.Yes(B.Blocks.are_bare(bs))) -> {Bp.Homes.has(Bp.Blocks.homes(bs), Nt.Home.def{s, k}) == Blocks.has(bs, s, k) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, +w, +n, +c}, +rest}:
      +t2 = B.Code.is_bare(c)
      +t1 = Fl.Way.fits(w, n)
      +b1 = {K1.and.l(Bool.and(t1, t2), B.Blocks.are_bare(rest), b0) : K1.Yes(Bool.and(t1, t2))}
      %blocks.homes(rest, s, k, K1.and.r(Bool.and(t1, t2), B.Blocks.are_bare(rest), b0)) : {Bp.Homes.has(Bp.Code.homes(c, Bp.Blocks.homes(rest)), Nt.Home.def{s, k}) == Bool.or(Code.has(c, s, k), _) : Bool}
      code.homes(c, Bp.Blocks.homes(rest), s, k, K1.and.r(t1, t2, b1))

# Expressions
# -----------

def swap(a: Bool, +b: Bool, h: K1.Yes(Bool.or(a, b))) -> K1.Yes(Bool.or(b, a)):
  match a:
    case True{}:
      Boo.or.r(b, a, {==})
    case False{}:
      Boo.or.l(b, a, h)

def assoc(a: Bool, -b: Bool, -c: Bool, h: K1.Yes(Bool.or(a, Bool.or(b, c)))) -> K1.Yes(Bool.or(Bool.or(a, b), c)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def atom.exp(a: Fl.Atom, +env: Sl.Env, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Atom.has(a, s, k))) -> K1.Yes(has.exp(env, a, s, k)):
  match a:
    case Fl.Atom.loc{_}:
      K1.ff(K1.Yes(has.exp(env, a, s, k)), g)
    case Fl.Atom.imm{_}:
      g

def one.exp(+env: Sl.Env, +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Atom.has(a, s, k))) -> K1.Yes(Fun.Exps.has([Sl.Atom.exp(env, a)], s, k)):
  Boo.or.l(has.exp(env, a, s, k), False{}, atom.exp(a, env, s, k, g))

def two.exps(+env: Sl.Env, +a: Fl.Atom, +b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)))) -> K1.Yes(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k)):
  Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), has.exp(env, a, s, k), Fun.Exps.has([Sl.Atom.exp(env, b)], s, k), g, q => atom.exp(a, env, s, k, q), q => one.exp(env, b, s, k, q))

def atoms.exps(as: List<&2, Fl.Atom>, +env: Sl.Env, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Atoms.has(as, s, k))) -> K1.Yes(Fun.Exps.has(Sl.Atom.exps(env, as), s, k)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      Boo.or.map(Atom.has(a, s, k), Atoms.has(rest, s, k), has.exp(env, a, s, k), Fun.Exps.has(Sl.Atom.exps(env, rest), s, k), g, q => atom.exp(a, env, s, k, q), q => atoms.exps(rest, env, s, k, q))

def exps.app(es: List<&2, Nt.Exp>, +r: List<&2, Nt.Exp>, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Fun.Exps.has(es, s, k))) -> K1.Yes(Fun.Exps.has(List.append(&2, Nt.Exp, es, r), s, k)):
  match es:
    case Nil{}:
      K1.ff(K1.Yes(Fun.Exps.has(r, s, k)), g)
    case Con{+e, +rest}:
      Boo.or.map(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), Fun.Exp.has(e, s, k), Fun.Exps.has(List.append(&2, Nt.Exp, rest, r), s, k), g, q => q, q => exps.app(rest, r, s, k, q))

# Operations
# ----------
#
# The code c after an operation keeps its names (..keep), and the words of the operation are
# written (..has).

def special.keep(sp: Nt.Special, es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Ctor.special(sp, j, es, c), s, k)):
  match sp es:
    case Nt.Special.succ{} Nil{}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.succ{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.succ{} Con{+x, Con{+y, +es}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Nil{}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Con{+y, Nil{}}}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Con{+y, Con{+z, +es}}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, Con{z, es}}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Nil{}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Con{+x, Con{+y, +es}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.zero{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wnil{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.none{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)

def special.has(sp: Nt.Special, es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Fun.Exps.has(es, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Ctor.special(sp, j, es, c), s, k)):
  match sp es:
    case Nt.Special.succ{} Nil{}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.succ{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.succ{} Con{+x, Con{+y, +es}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Nil{}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Con{+y, Nil{}}}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Con{+y, Con{+z, +es}}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, Con{z, es}}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Nil{}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Con{+x, Con{+y, +es}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.zero{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wnil{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.none{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)

def Hold.words(es: List<&2, Nt.Exp>, f: Nt.Fn) -> List<&2, Nt.Exp>:
  match es:
    case Nil{}:
      es
    case Con{_, +rest}:
      Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, rest), f}}, es}

def hold.keep(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Hold.cell(es, w, t, f, c), s, k)):
  match es:
    case Nil{}:
      Boo.or.r(Fun.Wd.has(w, s, k), Fun.Ins.has(c, s, k), h)
    case Con{+e, +rest}:
      Boo.or.r(Fun.Exps.has(Hold.words(es, f), s, k), Fun.Ins.has(c, s, k), h)

def hold.has(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), e: {Fun.Fn.is(f, s, k) == Fun.Wd.has(w, s, k) : Bool}, g: K1.Yes(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> K1.Yes(Fun.Ins.has(Sl.Hold.cell(es, w, t, f, c), s, k)):
  match es:
    case Nil{}:
      Boo.or.l(Fun.Wd.has(w, s, k), Fun.Ins.has(c, s, k), (%e : K1.Yes(_); Boo.or.case(Fun.Fn.is(f, s, k), False{}, K1.Yes(Fun.Fn.is(f, s, k)), g, q => q, q => K1.ff(K1.Yes(Fun.Fn.is(f, s, k)), q))))
    case Con{+x, +rest}:
      Boo.or.l(Fun.Exps.has(Hold.words(es, f), s, k), Fun.Ins.has(c, s, k), g)

def op.keep(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), +h: K1.Yes(Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Op.ins(o, env, l, c), s, k)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      Boo.or.r(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), h)
    case Fl.Op.con{+a, +b}:
      Boo.or.r(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), h)
    case Fl.Op.ctor{+j, +as}:
      +t1 = special.keep(Nt.Special.of(j), Sl.Atom.exps(env, as), j, c, s, k, h)
      {\{Sl.Tree.node: Boo.or.r(Fun.Exps.has(Sl.Atom.exps(env, as), s, k), Fun.Ins.has(c, s, k), h); \{Sl.Tree.leaf: t1; \{Sl.Tree.none: t1; \{}}}} : @t2: Sl.Tree -> K1.Yes(Fun.Ins.has(Sl.Ctor.ins(t2, j, Sl.Atom.exps(env, as), c), s, k))}(Sl.Tree.of(j, Te.length.of2(env, as)))
    case Fl.Op.fun{+f, +as}:
      hold.keep(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, s, k, h)
    case Fl.Op.exp{+f, +as}:
      hold.keep(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, s, k, h)
    case Fl.Op.prim{+p, _, _}:
      By.bool(Sl.Prim.grows(p), grows => K1.Yes(Fun.Ins.has(Sl.Prim.ins(grows, l, c), s, k)), h, h)
    case Fl.Op.pick{_, _, _, +x, +y}:
      Boo.or.r(Bool.or(has.exp(env, x, s, k), has.exp(env, y, s, k)), Fun.Ins.has(c, s, k), h)
    case Fl.Op.whole{+x}:
      +t3 = Sl.Atom.exp(env, x)
      +t4: Nt.Exp = Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, t3, Sl.Exp.any(), Nt.Exp.loc{l}, t3}
      Boo.or.r(Fun.Exps.has([Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, t3, Sl.Exp.any(), Nt.Exp.load{t3, 0n}, t3}, Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, t3, Sl.Exp.any(), Nt.Exp.load{t3, 1n}, t3}], s, k), Fun.Ins.has(Nt.Ins.let{t4, c}, s, k), Boo.or.r(Fun.Exp.has(t4, s, k), Fun.Ins.has(c, s, k), h))

def op.has(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Op.has(o, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Op.ins(o, env, l, c), s, k)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), two.exps(env, a, b, s, k, g))
    case Fl.Op.con{+a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), two.exps(env, a, b, s, k, g))
    case Fl.Op.ctor{+j, +as}:
      +t1 = Sl.Atom.exps(env, as)
      {\{Sl.Tree.node: Boo.or.l(Fun.Exps.has(t1, s, k), Fun.Ins.has(c, s, k), atoms.exps(as, env, s, k, g)); \{Sl.Tree.leaf: special.has(Nt.Special.of(j), t1, j, c, s, k, atoms.exps(as, env, s, k, g)); \{Sl.Tree.none: special.has(Nt.Special.of(j), t1, j, c, s, k, atoms.exps(as, env, s, k, g)); \{}}}} : @t2: Sl.Tree -> K1.Yes(Fun.Ins.has(Sl.Ctor.ins(t2, j, t1, c), s, k))}(Sl.Tree.of(j, Te.length.of2(env, as)))
    case Fl.Op.fun{+f, +as}:
      hold.has(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, s, k, {==}, Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k), g, q => q, q => atoms.exps(as, env, s, k, q)))
    case Fl.Op.exp{+f, +as}:
      hold.has(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, s, k, {==}, Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k), g, q => q, q => atoms.exps(as, env, s, k, q)))
    case Fl.Op.prim{_, _, _}:
      K1.ff(K1.Yes(Fun.Ins.has(Sl.Op.ins(o, env, l, c), s, k)), g)
    case Fl.Op.pick{_, _, _, +x, +y}:
      Boo.or.l(Bool.or(has.exp(env, x, s, k), has.exp(env, y, s, k)), Fun.Ins.has(c, s, k), Boo.or.map(Atom.has(x, s, k), Atom.has(y, s, k), has.exp(env, x, s, k), has.exp(env, y, s, k), g, q => atom.exp(x, env, s, k, q), q => atom.exp(y, env, s, k, q)))

# Calls
# -----
    case Fl.Op.whole{+x}:
      -t4: Nt.Test = Nt.Test.pair{Bk.Quan.Q2{}}
      +t3 = Sl.Atom.exp(env, x)
      -t6: Nt.Exp = Nt.Exp.if{t4, t3, Sl.Exp.any(), Nt.Exp.load{t3, 1n}, t3}
      -t5: Nt.Exp = Nt.Exp.if{t4, t3, Sl.Exp.any(), Nt.Exp.load{t3, 0n}, t3}
      Boo.or.l(Fun.Exps.has([t5, t6], s, k), Fun.Ins.has(Nt.Ins.let{Nt.Exp.if{t4, t3, Sl.Exp.any(), Nt.Exp.loc{l}, t3}, c}, s, k),
        Boo.or.l(Fun.Exp.has(t5, s, k), Fun.Exps.has([t6], s, k), Boo.or.r(Fun.Exp.has(Nt.Exp.load{t3, 0n}, s, k), has.exp(env, x, s, k), atom.exp(x, env, s, k, g))))

def words.has(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k)))) -> K1.Yes(Fun.Exps.has(Sl.Call.words(d, f, x, fr), s, k)):
  match d:
    case False{}:
      Boo.or.map(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k), Fun.Exp.has(f, s, k), Fun.Exps.has([x, fr], s, k), g, q => q, q => Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exps.has([fr], s, k), q))
    case True{}:
      Boo.or.map(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k), Fun.Exp.has(f, s, k), Fun.Exps.has([x, fr, Nt.Exp.imm{Nt.Wd.nil{}}], s, k), g, q => q, q => Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exps.has([fr, Nt.Exp.imm{Nt.Wd.nil{}}], s, k), q))

def app.else(+f: Nt.Exp, +d: Bool, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k)))) -> K1.Yes(Fun.Ins.has(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, fr)}, Sl.Ins.stuck()}, s, k)):
  +w = Fun.Exps.has(Sl.Call.words(d, f, x, fr), s, k)
  Boo.or.r(Fun.Exp.has(f, s, k), Bool.or(w, False{}), Boo.or.l(w, False{}, words.has(d, f, x, fr, s, k, g)))

def app.has(e: Nt.Exp, +d: Bool, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Fun.Exp.has(e, s, k), Fun.Exp.has(x, s, k)))) -> K1.Yes(Fun.Ins.has(Sl.Ins.app(d, e, x, fr), s, k)):
  match e:
    case Nt.Exp.imm{Nt.Wd.fun{+a}}:
      words.has(d, e, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.ptr{+a, +b, +c, +uw13}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.ctor{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.odd{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.lab{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.nat{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.word{+a, +b}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.u32{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.exp{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.hdr{+a, +b}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.fwd{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.num{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.slot{+a, +b}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.raw{+a}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.arr{+a, +b, +c, +uw14}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.flat{+a, +b}}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.loc{+a}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.reg{+a}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.load{+a, +b}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.field{+a, +b, +c}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.byte{+a, +b}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.op{+a, +b, +c}:
      app.else(e, d, x, fr, s, k, g)
    case Nt.Exp.if{+a, +b, +c, +e, +f}:
      app.else(Nt.Exp.if{a, b, c, e, f}, d, x, fr, s, k, g)

# Codes
# -----

def Gen.ins(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}:
      c

def has.ins(c: Fl.Code, env: Sl.Env, fr: Nt.Exp, n: Nat, s: Nt.Side, k: Fun.Name()) -> Bool:
  Fun.Ins.has(Gen.ins(Sl.Code.gen(c, env, fr, n)), s, k)


# x: what f names itself, besides the code that it gets
# what names something in the call for an array
def look.far(a: Bool, u: Bool, i: Bool, c: Bool, d: Bool, h: K1.Yes(Bool.or(a, Bool.or(c, d)))) -> K1.Yes(Bool.or(Bool.or(a, Bool.or(u, Bool.or(i, False{}))), Bool.or(d, c))):
  match a u i c d:
    case _ True{} True{} True{} True{}:
      {==}
    case _ True{} True{} True{} False{}:
      {==}
    case _ True{} True{} False{} True{}:
      {==}
    case _ True{} True{} False{} False{}:
      {==}
    case _ True{} False{} True{} True{}:
      {==}
    case _ True{} False{} True{} False{}:
      {==}
    case _ True{} False{} False{} True{}:
      {==}
    case _ True{} False{} False{} False{}:
      {==}
    case _ False{} True{} True{} True{}:
      {==}
    case _ False{} True{} True{} False{}:
      {==}
    case _ False{} True{} False{} True{}:
      {==}
    case _ False{} True{} False{} False{}:
      {==}
    case _ False{} False{} True{} True{}:
      {==}
    case _ False{} False{} True{} False{}:
      {==}
    case _ False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{}:
      h

def write.far(a: Bool, u: Bool, v: Bool, i: Bool, c: Bool, d: Bool, h: K1.Yes(Bool.or(Bool.or(a, v), Bool.or(c, d)))) -> K1.Yes(Bool.or(Bool.or(a, Bool.or(u, Bool.or(v, Bool.or(i, False{})))), Bool.or(d, c))):
  match a u v i c d:
    case _ True{} True{} True{} True{} True{}:
      {==}
    case _ True{} True{} True{} True{} False{}:
      {==}
    case _ True{} True{} True{} False{} True{}:
      {==}
    case _ True{} True{} True{} False{} False{}:
      {==}
    case _ True{} True{} False{} True{} True{}:
      {==}
    case _ True{} True{} False{} True{} False{}:
      {==}
    case _ True{} True{} False{} False{} True{}:
      {==}
    case _ True{} True{} False{} False{} False{}:
      {==}
    case _ True{} False{} True{} True{} True{}:
      {==}
    case _ True{} False{} True{} True{} False{}:
      {==}
    case _ True{} False{} True{} False{} True{}:
      {==}
    case _ True{} False{} True{} False{} False{}:
      {==}
    case _ True{} False{} False{} True{} True{}:
      {==}
    case _ True{} False{} False{} True{} False{}:
      {==}
    case _ True{} False{} False{} False{} True{}:
      {==}
    case _ True{} False{} False{} False{} False{}:
      {==}
    case _ False{} True{} True{} True{} True{}:
      {==}
    case _ False{} True{} True{} True{} False{}:
      {==}
    case _ False{} True{} True{} False{} True{}:
      {==}
    case _ False{} True{} True{} False{} False{}:
      {==}
    case _ False{} True{} False{} True{} True{}:
      {==}
    case _ False{} True{} False{} True{} False{}:
      {==}
    case _ False{} True{} False{} False{} True{}:
      {==}
    case _ False{} True{} False{} False{} False{}:
      {==}
    case _ False{} False{} True{} True{} True{}:
      {==}
    case _ False{} False{} True{} True{} False{}:
      {==}
    case _ False{} False{} True{} False{} True{}:
      {==}
    case _ False{} False{} True{} False{} False{}:
      {==}
    case _ False{} False{} False{} True{} True{}:
      {==}
    case _ False{} False{} False{} True{} False{}:
      {==}
    case _ False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      h

def write.near(a: Bool, i: Bool, v: Bool, c: Bool, d: Bool, h: K1.Yes(Bool.or(Bool.or(a, v), Bool.or(c, d)))) -> K1.Yes(Bool.or(Bool.or(a, Bool.or(i, Bool.or(v, False{}))), Bool.or(d, c))):
  match a i v c d:
    case _ True{} True{} True{} True{}:
      {==}
    case _ True{} True{} True{} False{}:
      {==}
    case _ True{} True{} False{} True{}:
      {==}
    case _ True{} True{} False{} False{}:
      {==}
    case _ True{} False{} True{} True{}:
      {==}
    case _ True{} False{} True{} False{}:
      {==}
    case _ True{} False{} False{} True{}:
      {==}
    case _ True{} False{} False{} False{}:
      {==}
    case _ False{} True{} True{} True{}:
      {==}
    case _ False{} True{} True{} False{}:
      {==}
    case _ False{} True{} False{} True{}:
      {==}
    case _ False{} True{} False{} False{}:
      {==}
    case _ False{} False{} True{} True{}:
      {==}
    case _ False{} False{} True{} False{}:
      {==}
    case _ False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{}:
      h

def with.or(g0: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -x: Bool, -s: Nt.Side, -k: Fun.Name(), h: K1.Yes(Bool.or(x, Fun.Ins.has(Gen.ins(g0), s, k))), w: @+c: Nt.Ins -> K1.Yes(Bool.or(x, Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Ins.has(f(c), s, k))) ->
  K1.Yes(Fun.Ins.has(Gen.ins(Sl.Gen.with(g0, m, f)), s, k)):
  match g0:
    case Sl.Gen{+c, _}:
      w(c, h)

def or.or(g1: Sl.Gen, g2: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -x: Bool, -s: Nt.Side, -k: Fun.Name(), h: K1.Yes(Bool.or(x, Bool.or(Fun.Ins.has(Gen.ins(g1), s, k), Fun.Ins.has(Gen.ins(g2), s, k)))),
  w: @+c: Nt.Ins -> @+d: Nt.Ins -> K1.Yes(Bool.or(x, Bool.or(Fun.Ins.has(c, s, k), Fun.Ins.has(d, s, k)))) -> K1.Yes(Fun.Ins.has(f(c, d), s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Gen.or(g1, g2, f)), s, k)):
  match g1 g2:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      w(c, d, h)

def fields.keep(n: Nat, +j: Fun.Name(), +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Ins.has(Sl.Ins.fields(n, j, e, i, c), s, k)):
  match n:
    case 0n:
      h
    case 1n+(+p):
      fields.keep(p, j, e, 1n+i, c, s, k, h)

# the case of a constructor
def arm.else(+e0: Nt.Exp, +r: Nat, +j: Fun.Name(), +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Sl.Env -> @+n2: Nat -> K1.Yes(Fun.Ins.has(Gen.ins(go(e2, n2)), s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Gen.with(go(Te.with.locs2(r, n, env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, j, e0, 0n, c))), s, k)):
  with.or(go(Te.with.locs2(r, n, env), Nat.add(r, n)), 0n, z => Sl.Ins.fields(r, j, e0, 0n, z), False{}, s, k, w(Te.with.locs2(r, n, env), Nat.add(r, n)), z => q => fields.keep(r, j, e0, 0n, z, s, k, q))

def with.two(g0: Sl.Gen, -m: Nat, f: Nt.Ins -> Nt.Ins, -g: Nt.Ins -> Nt.Ins, -s: Nt.Side, -k: Fun.Name(), h: K1.Yes(Fun.Ins.has(Gen.ins(g0), s, k)), u: @+z: Nt.Ins -> K1.Yes(Fun.Ins.has(z, s, k)) -> K1.Yes(Fun.Ins.has(f(z), s, k)), w: @+z: Nt.Ins -> K1.Yes(Fun.Ins.has(z, s, k)) -> K1.Yes(Fun.Ins.has(g(z), s, k))) ->
  K1.Yes(Fun.Ins.has(Gen.ins(Sl.Gen.with(Sl.Gen.with(g0, m, f), 0n, g)), s, k)):
  match g0:
    case Sl.Gen{+c, _}:
      w(f(c), u(c, h))

def bind.has(e: Nt.Exp, +n: Nat, -m: Nat, go: Nat -> Nat -> Sl.Gen, f: Nat -> Nat -> Nt.Ins -> Nt.Ins, +s: Nt.Side, +k: Fun.Name(), w: @+l: Nat -> @+n2: Nat -> K1.Yes(Fun.Ins.has(Gen.ins(go(l, n2)), s, k)),
  up: @+l: Nat -> @+n2: Nat -> @+z: Nt.Ins -> K1.Yes(Fun.Ins.has(z, s, k)) -> K1.Yes(Fun.Ins.has(f(l, n2, z), s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Exp.bind(e, n, l => n2 => Sl.Gen.with(go(l, n2), m, z => f(l, n2, z)))), s, k)):
  match e:
    case Nt.Exp.loc{+l}:
      with.or(go(l, n), m, z => f(l, n, z), False{}, s, k, w(l, n), z => q => up(l, n, z, q))
    case Nt.Exp.imm{+a}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.reg{+a}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.load{+a, +b}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.field{+a, +b, +c}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.byte{+a, +b}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.op{+a, +b, +c}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.if{+a, +b, +c, +p, +o}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{e, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), z => q => Boo.or.r(Fun.Exp.has(e, s, k), Fun.Ins.has(z, s, k), q))

def arm.gen(f: Sl.Fields, t: Sl.Tree, e: Nt.Exp, +r: Nat, +j: Fun.Name(), +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Sl.Env -> @+n2: Nat -> K1.Yes(Fun.Ins.has(Gen.ins(go(e2, n2)), s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Arm.gen(f, t, r, j, e, n, env, go)), s, k)):
  match f t e:
    case _ Sl.Tree.node{} +e0:
      bind.has(e0, n, 0n, +l => +n2 => go(Te.with.loc2(n2, env), 2n+n2), +l => +n2 => c => Te.let.half(l, c), s, k,
        l => +n2 => w(Te.with.loc2(n2, env), 2n+n2), l => n2 => z => q => q)
    case _ Sl.Tree.leaf{} +e0:
      bind.has(e0, n, Sl.Row.most(), +l => +n2 => go(Te2.snoc.loc(env, n2), 1n+n2), +l => +n2 => c => Te.fix.ptr(l, c), s, k,
        l => +n2 => w(Te2.snoc.loc(env, n2), 1n+n2), l => n2 => z => q => q)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.loc{+l}:
      w(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.imm{+a}:
      arm.else(e, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.reg{+a}:
      arm.else(e, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.load{+a, +b}:
      arm.else(e, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.field{+a, +b, +c}:
      arm.else(Nt.Exp.field{a, b, c}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.byte{+a, +b}:
      arm.else(e, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.op{+a, +b, +c}:
      arm.else(Nt.Exp.op{a, b, c}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.if{+a, +b, +c, +p, +o}:
      arm.else(Nt.Exp.if{a, b, c, p, o}, r, j, n, env, go, s, k, w)
    case Sl.Fields.let{} Sl.Tree.none{} +e0:
      arm.else(e0, r, j, n, env, go, s, k, w)

# a code with a name is not stuck
def stuck.no(o: Fl.Code, -b: Bool, -x: Bool, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Code.has(o, s, k)), i: K1.Yes(x)) -> K1.Yes(Bool.and(Bool.not(Bool.and(Sl.Code.is_stuck(o), b)), x)):
  match o:
    case Fl.Code.op{_, _}:
      i
    case Fl.Code.push{_, _, _}:
      i
    case Fl.Code.open{_, _}:
      i
    case Fl.Code.split{_, _, _}:
      i
    case Fl.Code.unpair{_, _}:
      i
    case Fl.Code.pair{_, _, _}:
      i
    case Fl.Code.data{_, _}:
      i
    case Fl.Code.rfl{_, _}:
      i
    case Fl.Code.mat{_, _, _, _}:
      i
    case Fl.Code.norm{_, _}:
      i
    case Fl.Code.arm{_, _, _, _, _, _}:
      i
    case Fl.Code.more{_, _, _}:
      i
    case Fl.Code.num{_, _, _, _}:
      i
    case Fl.Code.test{_, _, _, _, _}:
      i
    case Fl.Code.len{_, _, _}:
      i
    case Fl.Code.at{_, _, _, _, _}:
      i
    case Fl.Code.put{_, _, _, _, _, _}:
      i
    case Fl.Code.ret{_}:
      i
    case Fl.Code.eval{_}:
      i
    case Fl.Code.app{_, _, _}:
      i
    case Fl.Code.apply{_, _, _}:
      i
    case Fl.Code.jump{_, _}:
      i
    case Fl.Code.min{_, _}:
      i
    case Fl.Code.stuck{}:
      K1.ff(K1.Yes(Bool.and(Bool.not(Bool.and(True{}, b)), x)), h)

# the word of an atom in a local
def exp.local(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> K1.Yes(Fun.Ins.has(Gen.ins(go(e2, env2, n2)), s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Exp.local(e, i, env, n, go)), s, k)):
  match e:
    case Nt.Exp.load{+x, +j}:
      with.or(go(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, z => Nt.Ins.let{e, z}, False{}, s, k, w(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), z => q => q)
    case Nt.Exp.imm{+a}:
      w(e, env, n)
    case Nt.Exp.loc{+a}:
      w(e, env, n)
    case Nt.Exp.reg{+a}:
      w(e, env, n)
    case Nt.Exp.field{+a, +b, +c}:
      w(e, env, n)
    case Nt.Exp.byte{+a, +b}:
      w(e, env, n)
    case Nt.Exp.op{+a, +b, +c}:
      w(e, env, n)
    case Nt.Exp.if{+a, +b, +c, +p, +o}:
      w(e, env, n)

def local.has(a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> @x: (@q: K1.Yes(Atom.has(a, s, k)) -> K1.Yes(Fun.Exp.has(e, s, k))) -> K1.Yes(Fun.Ins.has(Gen.ins(go(e, env2, n2)), s, k))) ->
  K1.Yes(Fun.Ins.has(Gen.ins(Sl.Atom.local(a, env, n, go)), s, k)):
  match a:
    case Fl.Atom.loc{+i}:
      exp.local(Sl.Env.at(env, i), i, env, n, go, s, k, +e2 => env2 => n2 => w(e2, env2, n2, q => K1.ff(K1.Yes(Fun.Exp.has(e2, s, k)), q)))
    case Fl.Atom.imm{+v}:
      w(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, q => q)

# FACT: the instructions of a code name what it names. fr: the frame
def gen.has(c: Fl.Code, +env: Sl.Env, +fr: Nt.Exp, +n: Nat, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Code.has(c, s, k))) -> K1.Yes(has.ins(c, env, fr, n, s, k)):
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      +t1 = Sl.Code.gen(d, Te.snoc.loc(env, n), fr, 2n+n)
      Boo.or.case(Op.has(Fl.Op.whole{x}, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.whole{x}, d}, env, fr, n)), s, k)), g,
        q => with.or(t1, 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), True{}, s, k, {==}, z => y => op.has(Fl.Op.whole{x}, env, n, z, s, k, q)),
        q => with.or(t1, 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), False{}, s, k, gen.has(d, Te.snoc.loc(env, n), fr, 2n+n, s, k, q), z => y => op.keep(Fl.Op.whole{x}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      +t3 = Sl.Code.gen(d, Te.snoc.loc(env, n), fr, 2n+n)
      Boo.or.case(Op.has(Fl.Op.whole{x}, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.whole{x}, d}, env, fr, n)), s, k)), g,
        q => with.or(t3, 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), True{}, s, k, {==}, z => y => op.has(Fl.Op.whole{x}, env, n, z, s, k, q)),
        q => with.or(t3, 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), False{}, s, k, gen.has(d, Te.snoc.loc(env, n), fr, 2n+n, s, k, q), z => y => op.keep(Fl.Op.whole{x}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      +t4: Fl.Op = Fl.Op.tup{q_o, a_o, b_o}
      Boo.or.case(Op.has(t4, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t4, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t4), z => Sl.Op.ins(t4, env, n, z), True{}, s, k, {==}, z => y => op.has(t4, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t4), z => Sl.Op.ins(t4, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t4, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      +t5: Fl.Op = Fl.Op.con{a_o, b_o}
      Boo.or.case(Op.has(t5, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t5, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t5), z => Sl.Op.ins(t5, env, n, z), True{}, s, k, {==}, z => y => op.has(t5, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t5), z => Sl.Op.ins(t5, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t5, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      +t6: Fl.Op = Fl.Op.ctor{k_o, as_o}
      Boo.or.case(Op.has(t6, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t6, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t6), z => Sl.Op.ins(t6, env, n, z), True{}, s, k, {==}, z => y => op.has(t6, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t6), z => Sl.Op.ins(t6, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t6, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      +t7: Fl.Op = Fl.Op.fun{f_o, as_o}
      Boo.or.case(Op.has(t7, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t7, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t7), z => Sl.Op.ins(t7, env, n, z), True{}, s, k, {==}, z => y => op.has(t7, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t7), z => Sl.Op.ins(t7, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t7, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      +t8: Fl.Op = Fl.Op.exp{f_o, as_o}
      Boo.or.case(Op.has(t8, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t8, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t8), z => Sl.Op.ins(t8, env, n, z), True{}, s, k, {==}, z => y => op.has(t8, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t8), z => Sl.Op.ins(t8, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t8, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      +t9: Fl.Op = Fl.Op.prim{p_o, a_o, b_o}
      Boo.or.case(Op.has(t9, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t9, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t9), z => Sl.Op.ins(t9, env, n, z), True{}, s, k, {==}, z => y => op.has(t9, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t9), z => Sl.Op.ins(t9, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t9, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      +t10: Fl.Op = Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}
      Boo.or.case(Op.has(t10, s, k), Code.has(d, s, k), K1.Yes(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{t10, d}, env, fr, n)), s, k)), g,
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t10), z => Sl.Op.ins(t10, env, n, z), True{}, s, k, {==}, z => y => op.has(t10, env, n, z, s, k, q)),
        q => with.or(Te.gen.snoc(d, env, n, fr), Fl.Op.room(t10), z => Sl.Op.ins(t10, env, n, z), False{}, s, k, gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q), z => y => op.keep(t10, env, n, z, s, k, y)))
    case Fl.Code.push{+f, +as, +d}:
      +t13 = Fun.Exp.has(fr, s, k)
      +t12 = Fun.Fn.is(f, s, k)
      +t11 = Fun.Exps.has(Sl.Atom.exps(env, as), s, k)
      +w = Te.add.of2(as)
      with.or(Te.gen.loc(d, env, n), w, z => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{w, f}}, Con{fr, Sl.Atom.exps(env, as)}}, z}, Bool.or(t12, Bool.or(t13, t11)), s, k,
        Boo.or.map(Bool.or(t12, Atoms.has(as, s, k)), Code.has(d, s, k), Bool.or(t12, Bool.or(t13, t11)), Fun.Ins.has(Gen.ins(Te.gen.loc(d, env, n)), s, k), assoc(t12, Atoms.has(as, s, k), Code.has(d, s, k), g), q => Boo.or.map(t12, Atoms.has(as, s, k), t12, Bool.or(t13, t11), q, y => y, y => Boo.or.r(t13, t11, atoms.exps(as, env, s, k, y))), q => gen.has(d, env, Nt.Exp.loc{n}, 1n+n, s, k, q)), z => q => q)
    case Fl.Code.open{+a, +d}:
      +t15 = Sl.Code.gen(d, Te.with.locs(n, env), fr, 2n+n)
      +t14 = Fun.Exps.has([Sl.Atom.exp(env, a)], s, k)
      with.or(t15, 0n, z => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, a)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, a)], z}}, t14, s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), t14, Fun.Ins.has(Gen.ins(t15), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Te.with.locs(n, env), fr, 2n+n, s, k, q)), z => q => Boo.or.r(t14, Bool.or(t14, Fun.Ins.has(z, s, k)), q))
    case Fl.Code.split{+b, +a, +d}:
      +t16 = Fun.Exps.has([Sl.Atom.exp(env, a)], s, k)
      with.or(Te.gen.with(d, n, env, fr), Fl.Split.room(), z => Sl.Ins.pair(Sl.Atom.exp(env, a), Te2.if.first(b, n, z)), t16, s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), t16, Fun.Ins.has(Gen.ins(Te.gen.with(d, n, env, fr)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Te.with.loads(n, env), fr, 1n+n, s, k, q)), +z => q => Boo.or.map(t16, Fun.Ins.has(z, s, k), t16, Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.unpair{+a, +d}:
      +t17 = Sl.Code.gen(d, Te.with.loc3(n, env), fr, 2n+n)
      with.or(t17, Fl.Split.room(), z => Sl.Ins.pair(Sl.Atom.exp(env, a), Te2.let.flag(n, z)), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(t17), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Te.with.loc3(n, env), fr, 2n+n, s, k, q)), z => q => q)
    case Fl.Code.pair{+b, +a, +d}:
      +t18 = has.exp(env, a, s, k)
      with.or(Te.gen.with(d, n, env, fr), 0n, z => Nt.Ins.let{Sl.Atom.exp(env, a), Te2.if.first(b, n, z)}, t18, s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), t18, Fun.Ins.has(Gen.ins(Te.gen.with(d, n, env, fr)), s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, Te.with.loads(n, env), fr, 1n+n, s, k, q)), +z => q => Boo.or.map(t18, Fun.Ins.has(z, s, k), t18, Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.data{+a, +d}:
      +t19 = has.exp(env, a, s, k)
      with.or(Sl.Code.gen(d, env, fr, n), 0n, z => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), z, Sl.Ins.stuck()}, t19, s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), t19, has.ins(d, env, fr, n, s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, env, fr, n, s, k, q)), +z => q => Boo.or.map(t19, Fun.Ins.has(z, s, k), t19, Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.rfl{+a, +d}:
      +t20 = has.exp(env, a, s, k)
      with.or(Sl.Code.gen(d, env, fr, n), 0n, z => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), z, Sl.Ins.stuck()}, t20, s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), t20, has.ins(d, env, fr, n, s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, env, fr, n, s, k, q)), +z => q => Boo.or.map(t20, Fun.Ins.has(z, s, k), t20, Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.norm{+a, +d}:
      with.or(Te.gen.snoc(d, env, n, fr), Fl.Norm.room(), z => Sl.Ins.norm(Sl.Atom.exp(env, a), z), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(Te.gen.snoc(d, env, n, fr)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Te2.snoc.loc(env, n), fr, 1n+n, s, k, q)), z => q => q)
    case Fl.Code.mat{+a, +j, +h, +m}:
      +t21 = has.exp(env, a, s, k)
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.lab{j}, Sl.Atom.exp(env, a), Sl.Exp.any(), c1, Nt.Ins.if{Nt.Test.is_lab{}, Sl.Atom.exp(env, a), Sl.Exp.any(), c2, Sl.Ins.stuck()}}, t21, s, k, Boo.or.map(Atom.has(a, s, k), or.has(h, s, k, m), t21, Bool.or(has.ins(h, env, fr, n, s, k), has.ins(m, env, fr, n, s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), has.ins(h, env, fr, n, s, k), has.ins(m, env, fr, n, s, k), q, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y))),
        +c1 => +c2 => q => (+t23 = Fun.Ins.has(c1, s, k); (-t22 = Fun.Ins.has(c2, s, k); -t24 = Bool.or(t22, False{}); Boo.or.map(t21, Bool.or(t23, t22), t21, Bool.or(t23, Bool.or(t21, t24)), q, y => y, y => Boo.or.map(t23, t22, t23, Bool.or(t21, t24), y, x => x, x => Boo.or.r(t21, t24, Boo.or.l(t22, False{}, x)))))))
    case Fl.Code.more{+a, +h, +m}:
      +t25 = has.exp(env, a, s, k)
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), c2, c1}, t25, s, k, Boo.or.map(Atom.has(a, s, k), or.has(h, s, k, m), t25, Bool.or(has.ins(h, env, fr, n, s, k), has.ins(m, env, fr, n, s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), has.ins(h, env, fr, n, s, k), has.ins(m, env, fr, n, s, k), q, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y))),
        +c1 => +c2 => q => (+t27 = Fun.Ins.has(c2, s, k); (+t26 = Fun.Ins.has(c1, s, k); Boo.or.map(t25, Bool.or(t26, t27), t25, Bool.or(t27, t26), q, y => y, y => swap(t26, t27, y)))))
    case Fl.Code.test{+l, +a, +b, +h, +m}:
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.rel{l}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), c1, c2}, False{}, s, k, Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), has.ins(h, env, fr, n, s, k), has.ins(m, env, fr, n, s, k), g, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y)),
        c1 => c2 => q => Boo.or.r(has.exp(env, a, s, k), Bool.or(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k)), q))
    case Fl.Code.len{+a, +h, +m}:
      +t30 = Fun.Ins.has(Gen.ins(Te.gen.snoc(h, env, n, fr)), s, k)
      -t29 = Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k)
      +t28 = Fun.Exps.has([Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}], s, k)
      or.or(Te.gen.snoc(h, env, n, fr), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}), t28, s, k, Boo.or.map(Atom.has(a, s, k), or.has(h, s, k, m), t28, Bool.or(t30, t29), g, q => Boo.or.l(has.exp(env, a, s, k), Bool.or(Fun.Exp.has(Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}, s, k), False{}), atom.exp(a, env, s, k, q)), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), t30, t29, q, y => gen.has(h, Te2.snoc.loc(env, n), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => q => (+t32 = Fun.Ins.has(c2, s, k); (+t31 = Fun.Ins.has(c1, s, k); Boo.or.map(t28, Bool.or(t31, t32), t28, Bool.or(t32, t31), q, y => y, y => swap(t31, t32, y)))))
    case Fl.Code.at{+a, +u, +i, +h, +m}:
      +t35 = has.exp(env, a, s, k)
      +t34 = Te.gen.snoc(h, env, n, fr)
      +t33 = Sl.Code.gen(m, env, fr, 1n+n)
      with.or(Sl.Gen.or(t34, t33, c1 => c2 => Sl.Look.call(u, env, a, i, Te.if.none(n, c2, c1))), Sl.Row.most(), d => d, False{}, s, k, or.or(t34, t33, c1 => c2 => Sl.Look.call(u, env, a, i, Te.if.none(n, c2, c1)), t35, s, k, Boo.or.map(Atom.has(a, s, k), or.has(h, s, k, m), t35, Bool.or(Fun.Ins.has(Gen.ins(t34), s, k), Fun.Ins.has(Gen.ins(t33), s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(t34), s, k), Fun.Ins.has(Gen.ins(t33), s, k), q, y => gen.has(h, Te2.snoc.loc(env, n), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => +q => Ac.look(u, z => K1.Yes(Fun.Ins.has(z, s, k)), env, a, i, Te.if.none(n, c2, c1), look.far(t35, has.exp(env, u, s, k), has.exp(env, i, s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q), {\{True: \{True: \{True: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{False: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{}}}; \{False: \{True: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{False: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{False: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{}}}; \{False: \{True: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{False: \{True: h3 => {==}; \{False: h3 => h3; \{}}}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @i2: Bool -> @c4: Bool -> @d2: Bool -> @h3: K1.Yes(Bool.or(a2, Bool.or(c4, d2))) -> K1.Yes(Bool.or(Bool.or(a2, Bool.or(i2, False{})), Bool.or(d2, c4)))}(t35, has.exp(env, i, s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q))), z => q => q)
    case Fl.Code.put{+a, +u, +i, +v, +h, +m}:
      +t39 = Te.gen.snoc(h, env, n, fr)
      +t38 = has.exp(env, v, s, k)
      +t37 = has.exp(env, a, s, k)
      +t36 = Sl.Code.gen(m, env, fr, 1n+n)
      with.or(Sl.Gen.or(t39, t36, c1 => c2 => Sl.Write.call(u, env, a, i, v, Te.if.none(n, c2, c1))), Fl.Put.room(), d => d, False{}, s, k, or.or(t39, t36, c1 => c2 => Sl.Write.call(u, env, a, i, v, Te.if.none(n, c2, c1)), Bool.or(t37, t38), s, k, Boo.or.map(Bool.or(Atom.has(a, s, k), Atom.has(v, s, k)), or.has(h, s, k, m), Bool.or(t37, t38), Bool.or(Fun.Ins.has(Gen.ins(t39), s, k), Fun.Ins.has(Gen.ins(t36), s, k)), assoc(Atom.has(a, s, k), Atom.has(v, s, k), or.has(h, s, k, m), g), q => Boo.or.map(Atom.has(a, s, k), Atom.has(v, s, k), t37, t38, q, q => atom.exp(a, env, s, k, q), q => atom.exp(v, env, s, k, q)), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(t39), s, k), Fun.Ins.has(Gen.ins(t36), s, k), q, y => gen.has(h, Te2.snoc.loc(env, n), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => +q => Ac.write(u, z => K1.Yes(Fun.Ins.has(z, s, k)), env, a, i, v, Te.if.none(n, c2, c1), write.far(t37, has.exp(env, u, s, k), t38, has.exp(env, i, s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q), write.near(t37, has.exp(env, i, s, k), t38, Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q))), z => q => q)
    case Fl.Code.num{+t, +a, +h, +m}:
      local.has(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, fr, n2), Sl.Code.gen(m, env2, fr, n2), c1 => c2 => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), c1, c2}), s, k,
        +e => +env2 => +n2 => x => or.or(Sl.Code.gen(h, env2, fr, n2), Sl.Code.gen(m, env2, fr, n2), c1 => c2 => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), c1, c2}, Fun.Exp.has(e, s, k), s, k, Boo.or.map(Atom.has(a, s, k), or.has(h, s, k, m), Fun.Exp.has(e, s, k), Bool.or(has.ins(h, env2, fr, n2, s, k), has.ins(m, env2, fr, n2, s, k)), g, x, q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), has.ins(h, env2, fr, n2, s, k), has.ins(m, env2, fr, n2, s, k), q, y => gen.has(h, env2, fr, n2, s, k, y), y => gen.has(m, env2, fr, n2, s, k, y))),
        c1 => c2 => q => q))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m}:
      +t47 = Sl.Tree.of(j, r)
      +t45 = has.ins(o, env, fr, n, s, k)
      +t43 = Sl.Atom.exp(env, a)
      +t41 = Te.is_exact.of2(j, o, m, a, r)
      -t42 = Bool.or(Bool.and(Bool.not(t41), t45), has.ins(m, env, fr, n, s, k))
      +t40 = Sl.Exp.seen(Sl.Tree.named(j), t43)
      +t44 = Fun.Exp.has(t40, s, k)
      {\{Sl.Gen: +c5 => _ => \{Sl.Gen: +d3 => _ => \{Sl.Gen: +e3 => _ => h4 => By.bool(t41, only => @h2: K1.Yes(Bool.or(t44, Bool.or(Fun.Ins.has(c5, s, k), Bool.or(Bool.and(Bool.not(only), Fun.Ins.has(d3, s, k)), Fun.Ins.has(e3, s, k))))) -> K1.Yes(Fun.Ins.has(Sl.Arm.ins(only, j, r, t40, c5, d3, e3), s, k)), h2 => h2, h2 => (+x2 = t44; +p = Fun.Ins.has(c5, s, k); +q2 = Fun.Ins.has(d3, s, k); +r2 = Fun.Ins.has(e3, s, k); Boo.or.map(x2, Bool.or(p, Bool.or(q2, r2)), x2, Bool.or(Bool.or(x2, Bool.or(p, q2)), r2), h2, y2 => y2, y2 => Boo.or.map(Bool.or(p, q2), r2, Bool.or(x2, Bool.or(p, q2)), r2, assoc(p, q2, r2, y2), z2 => Boo.or.r(x2, Bool.or(p, q2), z2), z2 => z2))))(h4); \{}}; \{}}; \{}} : @g12: Sl.Gen -> @g22: Sl.Gen -> @g32: Sl.Gen -> @h4: K1.Yes(Bool.or(t44, Bool.or(Fun.Ins.has(Gen.ins(g12), s, k), Bool.or(Bool.and(Bool.not(t41), Fun.Ins.has(Gen.ins(g22), s, k)), Fun.Ins.has(Gen.ins(g32), s, k))))) -> K1.Yes(Fun.Ins.has(Gen.ins(Sl.Gen.or3(g12, g22, g32, c1 => c2 => c3 => Sl.Arm.ins(t41, j, r, t40, c1, c2, c3))), s, k))}(Sl.Arm.gen(Te.of.of(j), t47, r, j, t43, n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2)), Sl.Code.gen(o, env, fr, n), Sl.Code.gen(m, env, fr, n), Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), or.has(o, s, k, m)), t44, Bool.or(Fun.Ins.has(Gen.ins(Sl.Arm.gen(Te.of.of(j), t47, r, j, t43, n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2))), s, k), t42), g, q => (+t46 = atom.exp(a, env, s, k, q); {\{Sl.Tree.none: t46; \{Sl.Tree.leaf: t46; \{Sl.Tree.node: t46; \{}}}} : @t2: Sl.Tree -> K1.Yes(Fun.Exp.has(Sl.Exp.seen(t2, t43), s, k))}(Sl.Tree.named(j))), q => Boo.or.map(Code.has(h, s, k), or.has(o, s, k, m), Fun.Ins.has(Gen.ins(Sl.Arm.gen(Te.of.of(j), t47, r, j, t43, n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2))), s, k), t42, q, y => arm.gen(Te.of.of(j), t47, t43, r, j, n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2), s, k, e2 => n2 => gen.has(h, e2, fr, n2, s, k, y)), y => Boo.or.map(Code.has(o, s, k), Code.has(m, s, k), Bool.and(Bool.not(t41), t45), has.ins(m, env, fr, n, s, k), y, +x => stuck.no(o, Sl.Code.is_without(Sl.Arm.reach(Te.of.of(j)), m, a, j, r), t45, s, k, x, gen.has(o, env, fr, n, s, k, x)), x => gen.has(m, env, fr, n, s, k, x)))))
    case Fl.Code.ret{+a}:
      Boo.or.l(has.exp(env, a, s, k), Bool.or(Fun.Exp.has(fr, s, k), False{}), atom.exp(a, env, s, k, g))
    case Fl.Code.eval{+a}:
      Boo.or.l(has.exp(env, a, s, k), Bool.or(Fun.Ins.has(Sl.Ins.give(Sl.Atom.exp(env, a), fr), s, k), Fun.Ins.has(Te.if.any(env, a, fr), s, k)), atom.exp(a, env, s, k, g))
    case Fl.Code.app{+d, +a, +b}:
      app.has(Sl.Atom.exp(env, a), d, Sl.Atom.exp(env, b), fr, s, k, Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), has.exp(env, a, s, k), has.exp(env, b, s, k), g, q => atom.exp(a, env, s, k, q), q => atom.exp(b, env, s, k, q)))
    case Fl.Code.apply{_, +a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), has.exp(env, a, s, k), Bool.or(has.exp(env, b, s, k), Bool.or(Fun.Exp.has(fr, s, k), False{})), g, q => atom.exp(a, env, s, k, q), q => Boo.or.l(has.exp(env, b, s, k), Bool.or(Fun.Exp.has(fr, s, k), False{}), atom.exp(b, env, s, k, q)))
    case Fl.Code.jump{+f, +as}:
      Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps.then(env, as, [fr]), s, k), g, q => q, q => exps.app(Sl.Atom.exps(env, as), [fr], s, k, atoms.exps(as, env, s, k, q)))
    case Fl.Code.min{+a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(Te3.if.none(n, fr), s, k), two.exps(env, a, b, s, k, g))
    case Fl.Code.stuck{}:
      K1.ff(K1.Yes(has.ins(c, env, fr, n, s, k)), g)

# Functions
# ---------

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Fun.Ins.has(c, s, k))) -> K1.Yes(Fun.Fun.has(Sl.Fun.of(m, f, n, c), s, k)):
  match m:
    case 0n:
      h
    case 1n+(+p):
      Boo.or.r(Fun.Ins.has(Te3.jump.rt(n, p, f), s, k), Fun.Ins.has(c, s, k), h)

def gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Fun.Ins.has(Gen.ins(g), s, k))) -> K1.Yes(Fun.Fun.has(Sl.Gen.fun(g, f, n), s, k)):
  match g:
    case Sl.Gen{+c, +m}:
      fun.of(m, f, n, c, s, k, h)

def block.has(b: Fl.Block, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Blocks.has([b], s, k))) -> K1.Yes(Fun.Fun.has(Sl.Block.fun(b), s, k)):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      match w:
        case Fl.Way.run{}:
          +env = Te.of.locs(n)
          gen.fun(Te.gen.loc(c, env, n), f, 1n+n, s, k, gen.has(c, env, Nt.Exp.loc{n}, 1n+n, s, k, K1.or_f(Code.has(c, s, k), h)))
        case Fl.Way.fun{+d}:
          +env = Te.of.env(n)
          gen.fun(Sl.Code.gen(c, env, Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), s, k, gen.has(c, env, Nt.Exp.loc{2n}, Sl.Fun.words(d), s, k, K1.or_f(Code.has(c, s, k), h)))
        case Fl.Way.exp{}:
          +env = Sl.Env.of(Sl.Exp.loads(n, 0n, 1n))
          gen.fun(Sl.Code.gen(c, env, Nt.Exp.loc{1n}, 2n), f, 2n, s, k, gen.has(c, env, Nt.Exp.loc{1n}, 2n, s, k, K1.or_f(Code.has(c, s, k), h)))
        case Fl.Way.frame{}:
          +env = Te.of.loc(n)
          gen.fun(Sl.Code.gen(c, env, Te3.load.loc(), 2n), f, 2n, s, k, gen.has(c, env, Te3.load.loc(), 2n, s, k, K1.or_f(Code.has(c, s, k), h)))

def one.has(b: Fl.Block, +rest: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Blocks.has(Con{b, rest}, s, k))) -> K1.Yes(Bool.or(Blocks.has([b], s, k), Blocks.has(rest, s, k))):
  match b:
    case Fl.Block{_, _, _, +c}:
      Boo.or.map(Code.has(c, s, k), Blocks.has(rest, s, k), Bool.or(Code.has(c, s, k), False{}), Blocks.has(rest, s, k), h, q => Boo.or.l(Code.has(c, s, k), False{}, q), q => q)

def walk.has(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Blocks.has(bs, s, k))) -> K1.Yes(Fun.Funs.has(Sl.Funs.walk(bs, h, all), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{+b, +r}:
      Boo.or.map(Blocks.has([b], s, k), Blocks.has(r, s, k), Fun.Fun.has(Sl.Fun.walk(Sl.Walk.of(h, all, b), b), s, k), Fun.Funs.has(Sl.Funs.walk(r, h, all), s, k), one.has(b, r, s, k, g), z => {\{Sl.Walk.new: _ => _ => \{Fl.Block: +f => _ => +n => +c => g2 => (+env = Te.of.locs(n); {\{Sl.Gen: +c2 => m => \{Sl.Gen: +d => l => h2 => fun.of(Nat.max(m, l), f, 1n+n, Sl.New.fast(c2, d), s, k, Boo.or.l(Fun.Ins.has(c2, s, k), Bool.or(Fun.Ins.has(d, s, k), False{}), h2)); \{}}; \{}} : @g12: Sl.Gen -> @g22: Sl.Gen -> @h2: K1.Yes(Fun.Ins.has(Gen.ins(g12), s, k)) -> K1.Yes(Fun.Fun.has(Sl.Gen.fun(Sl.Gen.or(g12, g22, i => j => Sl.New.fast(i, j)), f, 1n+n), s, k))}(Te.gen.loc(c, env, n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), gen.has(c, env, Nt.Exp.loc{n}, 1n+n, s, k, K1.or_f(Code.has(c, s, k), g2)))); \{}}; \{Sl.Walk.size: _ => _ => b2 => g2 => block.has(b2, s, k, g2); \{Sl.Walk.get: _ => _ => b2 => g2 => block.has(b2, s, k, g2); \{Sl.Walk.set: _ => _ => b2 => g2 => block.has(b2, s, k, g2); \{Sl.Walk.none: b2 => g2 => block.has(b2, s, k, g2); \{}}}}}} : @t2: Sl.Walk -> @+b2: Fl.Block -> @g2: K1.Yes(Blocks.has([b2], s, k)) -> K1.Yes(Fun.Fun.has(Sl.Fun.walk(t2, b2), s, k))}(Sl.Walk.of(h, all, b), b, z), z => walk.has(r, h, all, s, k, z))

def each.has(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Blocks.has(bs, s, k))) -> K1.Yes(Fun.Funs.has(Sl.Blocks.each(bs), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{+b, +r}:
      Boo.or.map(Blocks.has([b], s, k), Blocks.has(r, s, k), Fun.Fun.has(Sl.Block.fun(b), s, k), Fun.Funs.has(Sl.Blocks.each(r), s, k), one.has(b, r, s, k, g), z => block.has(b, s, k, z), z => each.has(r, s, k, z))

# FACT: the functions of blocks name what the blocks name
def sel.has(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +h: K1.Yes(Blocks.has(bs, s, k))) -> K1.Yes(Fun.Funs.has(Sl.Blocks.sel(bs), s, k)):
  By.bool(Sl.Blocks.are_open(bs), open => K1.Yes(Fun.Funs.has(Sl.Funs.if(open, bs), s, k)), walk.has(bs, Sl.Blocks.home(bs), bs, s, k, h), each.has(bs, s, k, h))

def gen.is(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Gen.fun(g, f, n), s, k) == Fun.Fn.is(f, s, k) : Bool}:
  match g:
    case Sl.Gen{+c, +m}:
      By.nat(m, m2 => {Fun.Fun.is(Sl.Fun.of(m2, f, n, c), s, k) == Fun.Fn.is(f, s, k) : Bool}, {==}, _ => {==})

def Block.is(b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match b:
    case Fl.Block{f, _, _, _}:
      Fun.Fn.is(f, s, k)

def block.is(b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Block.fun(b), s, k) == Block.is(b, s, k) : Bool}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Te.of.locs(n), Nt.Exp.loc{n}, 1n+n), f, 1n+n, s, k)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.is(Sl.Code.gen(c, Te.of.env(n), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), s, k)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, s, k)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Te.of.loc(n), Te3.load.loc(), 2n), f, 2n, s, k)

# a block of the home h is not one of another home
def block.other(b: Fl.Block, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), e: K1.Yes(Te4.is_at.fn(b, h, u)), ne: K1.No(Nt.Home.is_eq(h, Nt.Home.def{s, k}))) -> K1.No(Block.is(b, s, k)):
  match b:
    case Fl.Block{+f, _, _, _}:
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Sam.fn.eq(f, Nt.Home.fn(h, u), e)) : K1.No(Fun.Fn.is(_, s, k))
      %{\{Nt.Home.def: _ => _ => {==}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {h2 == Bp.Fn.home(Nt.Home.fn(h2, u)) : Nt.Home}}(h) : K1.No(Nt.Home.is_eq(_, Nt.Home.def{s, k}))
      ne

def walk.apart(bs: List<&2, Fl.Block>, +g: Nt.Home, +all: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: K1.Yes(Fs.Blocks.are_of(bs, h, u)), +ne: K1.No(Nt.Home.is_eq(h, Nt.Home.def{s, k}))) -> Fun.Funs.apart(Sl.Funs.walk(bs, g, all), s, k):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (Equal.trans(Bool, Fun.Fun.is(Sl.Fun.walk(Sl.Walk.of(g, all, b), b), s, k), Block.is(b, s, k), False{}, {\{Sl.Walk.new: _ => _ => \{Fl.Block: f => _ => +n => +c => (+env = Te.of.locs(n); gen.is(Sl.Gen.or(Te.gen.loc(c, env, n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n, s, k)); \{}}; \{Sl.Walk.size: _ => _ => b2 => block.is(b2, s, k); \{Sl.Walk.get: _ => _ => b2 => block.is(b2, s, k); \{Sl.Walk.set: _ => _ => b2 => block.is(b2, s, k); \{Sl.Walk.none: b2 => block.is(b2, s, k); \{}}}}}} : @t2: Sl.Walk -> @+b2: Fl.Block -> {Fun.Fun.is(Sl.Fun.walk(t2, b2), s, k) == Block.is(b2, s, k) : Bool}}(Sl.Walk.of(g, all, b), b), block.other(b, h, u, s, k, K1.and.l(Te4.is_at.fn(b, h, u), Fs.Blocks.are_of(r, h, 1n+u), e), ne)),
        walk.apart(r, g, all, h, 1n+u, s, k, K1.and.r(Te4.is_at.fn(b, h, u), Fs.Blocks.are_of(r, h, 1n+u), e), ne))

def each.apart(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: K1.Yes(Fs.Blocks.are_of(bs, h, u)), +ne: K1.No(Nt.Home.is_eq(h, Nt.Home.def{s, k}))) -> Fun.Funs.apart(Sl.Blocks.each(bs), s, k):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (Equal.trans(Bool, Fun.Fun.is(Sl.Block.fun(b), s, k), Block.is(b, s, k), False{}, block.is(b, s, k), block.other(b, h, u, s, k, K1.and.l(Te4.is_at.fn(b, h, u), Fs.Blocks.are_of(r, h, 1n+u), e), ne)),
        each.apart(r, h, 1n+u, s, k, K1.and.r(Te4.is_at.fn(b, h, u), Fs.Blocks.are_of(r, h, 1n+u), e), ne))

# FACT: no function of the home h is one of another home
def sel.apart(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: K1.Yes(Fs.Blocks.are_of(bs, h, u)), +ne: K1.No(Nt.Home.is_eq(h, Nt.Home.def{s, k}))) -> Fun.Funs.apart(Sl.Blocks.sel(bs), s, k):
  By.bool(Sl.Blocks.are_open(bs), open => Fun.Funs.apart(Sl.Funs.if(open, bs), s, k), walk.apart(bs, Sl.Blocks.home(bs), bs, h, u, s, k, e, ne), each.apart(bs, h, u, s, k, e, ne))
