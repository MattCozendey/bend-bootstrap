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
import ./kit.bend as K
import ./walk_bare.bend as B
import ../../Flow/spec.bend as Fs
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo
import ../../Native/proofs/same.bend as Sam

# Names in Flow
# -------------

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

def Blocks.has(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.or(Code.has(c, s, k), Blocks.has(rest, s, k))

# The homes of a code
# -------------------

def nil.of(vs: Fl.Val, e: {Fl.Val.is_nil(vs) == True{} : Bool}) -> {vs == Fl.Val.nil{} : Fl.Val}:
  match vs:
    case Fl.Val.lab{+a}:
      K.ff({Fl.Val.lab{a} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff({Fl.Val.tup{a, b, c} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.ctor{+a, +b}:
      K.ff({Fl.Val.ctor{a, b} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.nat{+a}:
      K.ff({Fl.Val.nat{a} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.u32{+a}:
      K.ff({Fl.Val.u32{a} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.word{+a, +b}:
      K.ff({Fl.Val.word{a, b} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.odd{+a}:
      K.ff({Fl.Val.odd{a} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.fun{+a, +b}:
      K.ff({Fl.Val.fun{a, b} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.exp{+a, +b}:
      K.ff({Fl.Val.exp{a, b} == Fl.Val.nil{} : Fl.Val}, e)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.ff({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, e)

def val.homes(v: Fl.Val, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), b0: Boo.True(B.Val.is_bare(v))) -> {Bp.Homes.has(Bp.Val.homes(v, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(v), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}:
  match v:
    case Fl.Val.tup{+q, +a, +b}:
      K.ff({Bp.Homes.has(Bp.Val.homes(Fl.Val.tup{q, a, b}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.tup{q, a, b}), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}, b0)
    case Fl.Val.con{+a, +b}:
      K.ff({Bp.Homes.has(Bp.Val.homes(Fl.Val.con{a, b}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.con{a, b}), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}, b0)
    case Fl.Val.ctor{+a, +vs}:
      %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.ctor{a, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.ctor{a, _}), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}
      {==}
    case Fl.Val.fun{+a, +vs}:
      %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.fun{a, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.fun{a, _}), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}
      {==}
    case Fl.Val.exp{+a, +vs}:
      %Equal.sym(Fl.Val, vs, Fl.Val.nil{}, nil.of(vs, b0)) : {Bp.Homes.has(Bp.Val.homes(Fl.Val.exp{a, _}, r), Nt.Home.def{s, k}) == Bool.or(Fun.Wd.has(Sl.Wd.of(Fl.Val.exp{a, _}), s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}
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

def or.assoc.eq(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# what p has is in a, or in q; and what q has is in b, or in r
def two(-p: Bool, +a: Bool, -q: Bool, +b: Bool, +r: Bool, e: {p == Bool.or(a, q) : Bool}, f: {q == Bool.or(b, r) : Bool}) -> {p == Bool.or(Bool.or(a, b), r) : Bool}:
  %or.assoc.eq(a, b, r) : {p == _ : Bool}
  %f : {p == Bool.or(a, _) : Bool}
  e

def atom.homes(a: Fl.Atom, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), b0: Boo.True(B.Atom.is_bare(a))) -> {Bp.Homes.has(Bp.Atom.homes(a, r), Nt.Home.def{s, k}) == Bool.or(Atom.has(a, s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}:
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      val.homes(v, r, s, k, b0)

def atoms.homes(as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: Boo.True(B.Atoms.are_bare(as))) -> {Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}) == Bool.or(Atoms.has(as, s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atoms.homes(rest, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atoms.homes(rest, r), Nt.Home.def{s, k}), Atoms.has(rest, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atoms.homes(rest, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atoms.are_bare(rest), b0)), atoms.homes(rest, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atoms.are_bare(rest), b0)))

def op.homes(o: Fl.Op, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: Boo.True(B.Op.is_bare(o))) -> {Bp.Homes.has(Bp.Op.homes(o, r), Nt.Home.def{s, k}) == Bool.or(Op.has(o, s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}:
  match o:
    case Fl.Op.tup{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(b, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Op.con{+a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(b, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Op.ctor{_, +as}:
      atoms.homes(as, r, s, k, b0)
    case Fl.Op.fun{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Op.exp{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Op.prim{_, _, _}:
      {==}
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      +xy = {K.and.r(Bool.and(B.Atom.is_bare(a), B.Atom.is_bare(b)), Bool.and(B.Atom.is_bare(x), B.Atom.is_bare(y)), b0) : Boo.True(Bool.and(B.Atom.is_bare(x), B.Atom.is_bare(y)))}
      two(Bp.Homes.has(Bp.Atom.homes(x, Bp.Atom.homes(y, r)), Nt.Home.def{s, k}), Atom.has(x, s, k), Bp.Homes.has(Bp.Atom.homes(y, r), Nt.Home.def{s, k}), Atom.has(y, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(x, Bp.Atom.homes(y, r), s, k, K.and.l(B.Atom.is_bare(x), B.Atom.is_bare(y), xy)), atom.homes(y, r, s, k, K.and.r(B.Atom.is_bare(x), B.Atom.is_bare(y), xy)))
    case Fl.Op.whole{+x}:
      atom.homes(x, r, s, k, b0)

def code.homes(c: Fl.Code, +r: List<&2, Nt.Home>, +s: Nt.Side, +k: Fun.Name(), +b0: Boo.True(B.Code.is_bare(c))) -> {Bp.Homes.has(Bp.Code.homes(c, r), Nt.Home.def{s, k}) == Bool.or(Code.has(c, s, k), Bp.Homes.has(r, Nt.Home.def{s, k})) : Bool}:
  match c:
    case Fl.Code.op{+o, +d}:
      two(Bp.Homes.has(Bp.Op.homes(o, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Op.has(o, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), op.homes(o, Bp.Code.homes(d, r), s, k, K.and.l(B.Op.is_bare(o), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Op.is_bare(o), B.Code.is_bare(d), b0)))
    case Fl.Code.push{+f, +as, +d}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, Bp.Code.homes(d, r))}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Bool.or(Atoms.has(as, s, k), Code.has(d, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), {==}, two(Bp.Homes.has(Bp.Atoms.homes(as, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atoms.has(as, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atoms.homes(as, Bp.Code.homes(d, r), s, k, K.and.l(B.Atoms.are_bare(as), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atoms.are_bare(as), B.Code.is_bare(d), b0))))
    case Fl.Code.open{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.split{_, +a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.unpair{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.pair{_, +a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.data{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.rfl{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.norm{+a, +d}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(d, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(d, r), Nt.Home.def{s, k}), Code.has(d, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(d, r), s, k, K.and.l(B.Atom.is_bare(a), B.Code.is_bare(d), b0)), code.homes(d, r, s, k, K.and.r(B.Atom.is_bare(a), B.Code.is_bare(d), b0)))
    case Fl.Code.mat{+a, _, +h, +m}:
      +hm = {K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0) : Boo.True(Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))}
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.more{+a, +h, +m}:
      +hm = {K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0) : Boo.True(Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))}
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.num{_, +a, +h, +m}:
      +hm = {K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0) : Boo.True(Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))}
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm))))
    case Fl.Code.arm{+a, _, _, +h, +o, +m}:
      +hom = {K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), Bool.and(B.Code.is_bare(o), B.Code.is_bare(m))), b0) : Boo.True(Bool.and(B.Code.is_bare(h), Bool.and(B.Code.is_bare(o), B.Code.is_bare(m))))}
      +om = {K.and.r(B.Code.is_bare(h), Bool.and(B.Code.is_bare(o), B.Code.is_bare(m)), hom) : Boo.True(Bool.and(B.Code.is_bare(o), B.Code.is_bare(m)))}
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r)))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Bool.or(Code.has(o, s, k), Code.has(m, s, k))), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), Bool.and(B.Code.is_bare(o), B.Code.is_bare(m))), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(o, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(o, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r)), s, k, K.and.l(B.Code.is_bare(h), Bool.and(B.Code.is_bare(o), B.Code.is_bare(m)), hom)), two(Bp.Homes.has(Bp.Code.homes(o, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(o, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(o, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(o), B.Code.is_bare(m), om)), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(o), B.Code.is_bare(m), om)))))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      +hm = {K.and.r(Bool.and(B.Atom.is_bare(a), B.Atom.is_bare(b)), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0) : Boo.True(Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))}
      two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), hm)), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), hm)))
    case Fl.Code.len{+a, +h, +m}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0))), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(a), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), b0)))))
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), b0)), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), K.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))), K.and.r(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), b0))))), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), K.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))), K.and.r(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), b0)))))))
    case Fl.Code.put{+a, +n, +i, +v, +h, +m}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(v, Bp.Code.homes(h, Bp.Code.homes(m, r)))), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(v, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Bool.or(Atom.has(v, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k))), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(v, Bp.Code.homes(h, Bp.Code.homes(m, r))), s, k, K.and.l(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))))), b0)), two(Bp.Homes.has(Bp.Atom.homes(v, Bp.Code.homes(h, Bp.Code.homes(m, r))), Nt.Home.def{s, k}), Atom.has(v, s, k), Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(v, Bp.Code.homes(h, Bp.Code.homes(m, r)), s, k, K.and.l(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), K.and.r(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))), K.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), K.and.r(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))))), b0))))), two(Bp.Homes.has(Bp.Code.homes(h, Bp.Code.homes(m, r)), Nt.Home.def{s, k}), Code.has(h, s, k), Bp.Homes.has(Bp.Code.homes(m, r), Nt.Home.def{s, k}), Code.has(m, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), code.homes(h, Bp.Code.homes(m, r), s, k, K.and.l(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), K.and.r(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))), K.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), K.and.r(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))))), b0)))))), code.homes(m, r, s, k, K.and.r(B.Code.is_bare(h), B.Code.is_bare(m), K.and.r(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)), K.and.r(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))), K.and.r(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m)))), K.and.r(B.Atom.is_bare(a), Bool.and(B.Atom.is_bare(n), Bool.and(B.Atom.is_bare(i), Bool.and(B.Atom.is_bare(v), Bool.and(B.Code.is_bare(h), B.Code.is_bare(m))))), b0)))))))))
    case Fl.Code.ret{+a}:
      atom.homes(a, r, s, k, b0)
    case Fl.Code.eval{+a}:
      atom.homes(a, r, s, k, b0)
    case Fl.Code.app{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(b, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.apply{_, +a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(b, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.min{+a, +b}:
      two(Bp.Homes.has(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Nt.Home.def{s, k}), Atom.has(a, s, k), Bp.Homes.has(Bp.Atom.homes(b, r), Nt.Home.def{s, k}), Atom.has(b, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), atom.homes(a, Bp.Atom.homes(b, r), s, k, K.and.l(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)), atom.homes(b, r, s, k, K.and.r(B.Atom.is_bare(a), B.Atom.is_bare(b), b0)))
    case Fl.Code.jump{+f, +as}:
      two(Bp.Homes.has(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Nt.Home.def{s, k}), Fun.Fn.is(f, s, k), Bp.Homes.has(Bp.Atoms.homes(as, r), Nt.Home.def{s, k}), Atoms.has(as, s, k), Bp.Homes.has(r, Nt.Home.def{s, k}), {==}, atoms.homes(as, r, s, k, b0))
    case Fl.Code.stuck{}:
      {==}

def blocks.homes(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +b0: Boo.True(B.Blocks.are_bare(bs))) -> {Bp.Homes.has(Bp.Blocks.homes(bs), Nt.Home.def{s, k}) == Blocks.has(bs, s, k) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, +w, +n, +c}, +rest}:
      +b1 = {K.and.l(Bool.and(Fl.Way.fits(w, n), B.Code.is_bare(c)), B.Blocks.are_bare(rest), b0) : Boo.True(Bool.and(Fl.Way.fits(w, n), B.Code.is_bare(c)))}
      %blocks.homes(rest, s, k, K.and.r(Bool.and(Fl.Way.fits(w, n), B.Code.is_bare(c)), B.Blocks.are_bare(rest), b0)) : {Bp.Homes.has(Bp.Code.homes(c, Bp.Blocks.homes(rest)), Nt.Home.def{s, k}) == Bool.or(Code.has(c, s, k), _) : Bool}
      code.homes(c, Bp.Blocks.homes(rest), s, k, K.and.r(Fl.Way.fits(w, n), B.Code.is_bare(c), b1))

# Expressions
# -----------

def swap(a: Bool, +b: Bool, h: Boo.True(Bool.or(a, b))) -> Boo.True(Bool.or(b, a)):
  match a:
    case True{}:
      Boo.or.r(b, True{}, {==})
    case False{}:
      Boo.or.l(b, False{}, h)

def assoc(a: Bool, -b: Bool, -c: Bool, h: Boo.True(Bool.or(a, Bool.or(b, c)))) -> Boo.True(Bool.or(Bool.or(a, b), c)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def atom.exp(a: Fl.Atom, +env: Sl.Env, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Atom.has(a, s, k))) -> Boo.True(Fun.Exp.has(Sl.Atom.exp(env, a), s, k)):
  match a:
    case Fl.Atom.loc{+i}:
      K.ff(Boo.True(Fun.Exp.has(Sl.Atom.exp(env, Fl.Atom.loc{i}), s, k)), g)
    case Fl.Atom.imm{_}:
      g

def one.exp(+env: Sl.Env, +a: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Atom.has(a, s, k))) -> Boo.True(Fun.Exps.has([Sl.Atom.exp(env, a)], s, k)):
  Boo.or.l(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), False{}, atom.exp(a, env, s, k, g))

def two.exps(+env: Sl.Env, +a: Fl.Atom, +b: Fl.Atom, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)))) -> Boo.True(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k)):
  Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exps.has([Sl.Atom.exp(env, b)], s, k), g, q => atom.exp(a, env, s, k, q), q => one.exp(env, b, s, k, q))

def atoms.exps(as: List<&2, Fl.Atom>, +env: Sl.Env, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Atoms.has(as, s, k))) -> Boo.True(Fun.Exps.has(Sl.Atom.exps(env, as), s, k)):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      Boo.or.map(Atom.has(a, s, k), Atoms.has(rest, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exps.has(Sl.Atom.exps(env, rest), s, k), g, q => atom.exp(a, env, s, k, q), q => atoms.exps(rest, env, s, k, q))

def exps.app(es: List<&2, Nt.Exp>, +r: List<&2, Nt.Exp>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Fun.Exps.has(List.append(&2, Nt.Exp, es, r), s, k)):
  match es:
    case Nil{}:
      K.ff(Boo.True(Fun.Exps.has(r, s, k)), g)
    case Con{+e, +rest}:
      Boo.or.map(Fun.Exp.has(e, s, k), Fun.Exps.has(rest, s, k), Fun.Exp.has(e, s, k), Fun.Exps.has(List.append(&2, Nt.Exp, rest, r), s, k), g, q => q, q => exps.app(rest, r, s, k, q))

# Operations
# ----------
#
# The code c after an operation keeps its names (..keep), and the words of the operation are
# written (..has).

def special.keep(sp: Nt.Special, es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Ctor.special(sp, j, es, c), s, k)):
  match sp es:
    case Nt.Special.succ{} Nil{}:
      Boo.or.r(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.succ{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.succ{} Con{+x, Con{+y, +es}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Nil{}:
      Boo.or.r(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Con{+y, Nil{}}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, Nil{}}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wcon{} Con{+x, Con{+y, Con{+z, +es}}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, Con{z, es}}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Nil{}:
      Boo.or.r(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Con{+x, Nil{}}:
      Boo.or.r(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.u32{} Con{+x, Con{+y, +es}}:
      Boo.or.r(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.zero{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.wnil{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)
    case Nt.Special.none{} +es0:
      Boo.or.r(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), h)

def special.has(sp: Nt.Special, es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Fun.Ins.has(Sl.Ctor.special(sp, j, es, c), s, k)):
  match sp es:
    case Nt.Special.succ{} Nil{}:
      Boo.or.l(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.succ{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.succ{} Con{+x, Con{+y, +es}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Nil{}:
      Boo.or.l(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Con{+y, Nil{}}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, Nil{}}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wcon{} Con{+x, Con{+y, Con{+z, +es}}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, Con{z, es}}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Nil{}:
      Boo.or.l(Fun.Exps.has(Nil{}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Con{+x, Nil{}}:
      Boo.or.l(Fun.Exps.has(Con{x, Nil{}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.u32{} Con{+x, Con{+y, +es}}:
      Boo.or.l(Fun.Exps.has(Con{x, Con{y, es}}, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.zero{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.wnil{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)
    case Nt.Special.none{} +es0:
      Boo.or.l(Fun.Exps.has(es0, s, k), Fun.Ins.has(c, s, k), g)

def ctor.keep(t: Sl.Tree, +es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Ctor.ins(t, j, es, c), s, k)):
  match t:
    case Sl.Tree.node{}:
      Boo.or.r(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), h)
    case Sl.Tree.leaf{}:
      special.keep(Nt.Special.of(j), es, j, c, s, k, h)
    case Sl.Tree.none{}:
      special.keep(Nt.Special.of(j), es, j, c, s, k, h)

def ctor.has(t: Sl.Tree, +es: List<&2, Nt.Exp>, +j: Fun.Name(), +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Fun.Exps.has(es, s, k))) -> Boo.True(Fun.Ins.has(Sl.Ctor.ins(t, j, es, c), s, k)):
  match t:
    case Sl.Tree.node{}:
      Boo.or.l(Fun.Exps.has(es, s, k), Fun.Ins.has(c, s, k), g)
    case Sl.Tree.leaf{}:
      special.has(Nt.Special.of(j), es, j, c, s, k, g)
    case Sl.Tree.none{}:
      special.has(Nt.Special.of(j), es, j, c, s, k, g)

def Hold.words(es: List<&2, Nt.Exp>, f: Nt.Fn) -> List<&2, Nt.Exp>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, +rest}:
      Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, rest), f}}, Con{e, rest}}

def hold.keep(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Hold.cell(es, w, t, f, c), s, k)):
  match es:
    case Nil{}:
      Boo.or.r(Fun.Wd.has(w, s, k), Fun.Ins.has(c, s, k), h)
    case Con{+e, +rest}:
      Boo.or.r(Fun.Exps.has(Hold.words(Con{e, rest}, f), s, k), Fun.Ins.has(c, s, k), h)

def hold.has(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), e: {Fun.Fn.is(f, s, k) == Fun.Wd.has(w, s, k) : Bool}, g: Boo.True(Bool.or(Fun.Fn.is(f, s, k), Fun.Exps.has(es, s, k)))) -> Boo.True(Fun.Ins.has(Sl.Hold.cell(es, w, t, f, c), s, k)):
  match es:
    case Nil{}:
      Boo.or.l(Fun.Wd.has(w, s, k), Fun.Ins.has(c, s, k), (%e : Boo.True(_); Boo.or.case(Fun.Fn.is(f, s, k), False{}, Boo.True(Fun.Fn.is(f, s, k)), g, q => q, q => K.ff(Boo.True(Fun.Fn.is(f, s, k)), q))))
    case Con{+x, +rest}:
      Boo.or.l(Fun.Exps.has(Hold.words(Con{x, rest}, f), s, k), Fun.Ins.has(c, s, k), g)

def prim.keep(grows: Bool, +l: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Prim.ins(grows, l, c), s, k)):
  match grows:
    case True{}:
      h
    case False{}:
      h

def op.keep(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Op.ins(o, env, l, c), s, k)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      Boo.or.r(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), h)
    case Fl.Op.con{+a, +b}:
      Boo.or.r(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), h)
    case Fl.Op.ctor{+j, +as}:
      ctor.keep(Sl.Tree.of(j, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))), Sl.Atom.exps(env, as), j, c, s, k, h)
    case Fl.Op.fun{+f, +as}:
      hold.keep(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, s, k, h)
    case Fl.Op.exp{+f, +as}:
      hold.keep(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, s, k, h)
    case Fl.Op.prim{+p, +a, +b}:
      prim.keep(Sl.Prim.grows(p), l, c, s, k, h)
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      Boo.or.r(Bool.or(Fun.Exp.has(Sl.Atom.exp(env, x), s, k), Fun.Exp.has(Sl.Atom.exp(env, y), s, k)), Fun.Ins.has(c, s, k), h)
    case Fl.Op.whole{+x}:
      Boo.or.r(Fun.Exps.has([Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 0n}, Sl.Atom.exp(env, x)}, Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 1n}, Sl.Atom.exp(env, x)}], s, k), Fun.Ins.has(Nt.Ins.let{Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.loc{l}, Sl.Atom.exp(env, x)}, c}, s, k), Boo.or.r(Fun.Exp.has(Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.loc{l}, Sl.Atom.exp(env, x)}, s, k), Fun.Ins.has(c, s, k), h))

def op.has(o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Op.has(o, s, k))) -> Boo.True(Fun.Ins.has(Sl.Op.ins(o, env, l, c), s, k)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), two.exps(env, a, b, s, k, g))
    case Fl.Op.con{+a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(c, s, k), two.exps(env, a, b, s, k, g))
    case Fl.Op.ctor{+j, +as}:
      ctor.has(Sl.Tree.of(j, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))), Sl.Atom.exps(env, as), j, c, s, k, atoms.exps(as, env, s, k, g))
    case Fl.Op.fun{+f, +as}:
      hold.has(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, s, k, {==}, Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k), g, q => q, q => atoms.exps(as, env, s, k, q)))
    case Fl.Op.exp{+f, +as}:
      hold.has(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, s, k, {==}, Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k), g, q => q, q => atoms.exps(as, env, s, k, q)))
    case Fl.Op.prim{+p, +a, +b}:
      K.ff(Boo.True(Fun.Ins.has(Sl.Op.ins(Fl.Op.prim{p, a, b}, env, l, c), s, k)), g)
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      Boo.or.l(Bool.or(Fun.Exp.has(Sl.Atom.exp(env, x), s, k), Fun.Exp.has(Sl.Atom.exp(env, y), s, k)), Fun.Ins.has(c, s, k), Boo.or.map(Atom.has(x, s, k), Atom.has(y, s, k), Fun.Exp.has(Sl.Atom.exp(env, x), s, k), Fun.Exp.has(Sl.Atom.exp(env, y), s, k), g, q => atom.exp(x, env, s, k, q), q => atom.exp(y, env, s, k, q)))

# Calls
# -----
    case Fl.Op.whole{+x}:
      Boo.or.l(Fun.Exps.has([Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 0n}, Sl.Atom.exp(env, x)}, Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 1n}, Sl.Atom.exp(env, x)}], s, k), Fun.Ins.has(Nt.Ins.let{Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.loc{l}, Sl.Atom.exp(env, x)}, c}, s, k),
        Boo.or.l(Fun.Exp.has(Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 0n}, Sl.Atom.exp(env, x)}, s, k), Fun.Exps.has([Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, x), Sl.Exp.any(), Nt.Exp.load{Sl.Atom.exp(env, x), 1n}, Sl.Atom.exp(env, x)}], s, k), Boo.or.r(Fun.Exp.has(Nt.Exp.load{Sl.Atom.exp(env, x), 0n}, s, k), Fun.Exp.has(Sl.Atom.exp(env, x), s, k), atom.exp(x, env, s, k, g))))

def words.has(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k)))) -> Boo.True(Fun.Exps.has(Sl.Call.words(d, f, x, fr), s, k)):
  match d:
    case False{}:
      Boo.or.map(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k), Fun.Exp.has(f, s, k), Fun.Exps.has([x, fr], s, k), g, q => q, q => Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exps.has([fr], s, k), q))
    case True{}:
      Boo.or.map(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k), Fun.Exp.has(f, s, k), Fun.Exps.has([x, fr, Nt.Exp.imm{Nt.Wd.nil{}}], s, k), g, q => q, q => Boo.or.l(Fun.Exp.has(x, s, k), Fun.Exps.has([fr, Nt.Exp.imm{Nt.Wd.nil{}}], s, k), q))

def app.else(+f: Nt.Exp, +d: Bool, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Fun.Exp.has(f, s, k), Fun.Exp.has(x, s, k)))) -> Boo.True(Fun.Ins.has(Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, fr)}, Sl.Ins.stuck()}, s, k)):
  +w = Fun.Exps.has(Sl.Call.words(d, f, x, fr), s, k)
  Boo.or.r(Fun.Exp.has(f, s, k), Bool.or(w, False{}), Boo.or.l(w, False{}, words.has(d, f, x, fr, s, k, g)))

def app.has(e: Nt.Exp, +d: Bool, +x: Nt.Exp, +fr: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Fun.Exp.has(e, s, k), Fun.Exp.has(x, s, k)))) -> Boo.True(Fun.Ins.has(Sl.Ins.app(d, e, x, fr), s, k)):
  match e:
    case Nt.Exp.imm{Nt.Wd.fun{+a}}:
      words.has(d, Nt.Exp.imm{Nt.Wd.fun{a}}, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.ptr{+a, +b, +c, +uw13}}:
      app.else(Nt.Exp.imm{Nt.Wd.ptr{a, b, c, uw13}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.ctor{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.ctor{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.odd{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.odd{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.lab{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.lab{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      app.else(Nt.Exp.imm{Nt.Wd.rfl{}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      app.else(Nt.Exp.imm{Nt.Wd.opq{}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      app.else(Nt.Exp.imm{Nt.Wd.nil{}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.nat{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.nat{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.word{+a, +b}}:
      app.else(Nt.Exp.imm{Nt.Wd.word{a, b}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.u32{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.u32{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.exp{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.exp{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.none{}}:
      app.else(Nt.Exp.imm{Nt.Wd.none{}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.hdr{+a, +b}}:
      app.else(Nt.Exp.imm{Nt.Wd.hdr{a, b}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.fwd{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.fwd{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.adr{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.num{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.num{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.slot{+a, +b}}:
      app.else(Nt.Exp.imm{Nt.Wd.slot{a, b}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.raw{+a}}:
      app.else(Nt.Exp.imm{Nt.Wd.raw{a}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.arr{+a, +b, +c, +uw14}}:
      app.else(Nt.Exp.imm{Nt.Wd.arr{a, b, c, uw14}}, d, x, fr, s, k, g)
    case Nt.Exp.imm{Nt.Wd.flat{+a, +b}}:
      app.else(Nt.Exp.imm{Nt.Wd.flat{a, b}}, d, x, fr, s, k, g)
    case Nt.Exp.loc{+a}:
      app.else(Nt.Exp.loc{a}, d, x, fr, s, k, g)
    case Nt.Exp.reg{+a}:
      app.else(Nt.Exp.reg{a}, d, x, fr, s, k, g)
    case Nt.Exp.load{+a, +b}:
      app.else(Nt.Exp.load{a, b}, d, x, fr, s, k, g)
    case Nt.Exp.field{+a, +b, +c}:
      app.else(Nt.Exp.field{a, b, c}, d, x, fr, s, k, g)
    case Nt.Exp.byte{+a, +b}:
      app.else(Nt.Exp.byte{a, b}, d, x, fr, s, k, g)
    case Nt.Exp.op{+a, +b, +c}:
      app.else(Nt.Exp.op{a, b, c}, d, x, fr, s, k, g)
    case Nt.Exp.if{+a, +b, +c, +e, +f}:
      app.else(Nt.Exp.if{a, b, c, e, f}, d, x, fr, s, k, g)

# Codes
# -----

def Gen.ins(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}:
      c

# x: what f names itself, besides the code that it gets
# what names something in the call for an array
def look.far(a: Bool, u: Bool, i: Bool, c: Bool, d: Bool, h: Boo.True(Bool.or(a, Bool.or(c, d)))) -> Boo.True(Bool.or(Bool.or(a, Bool.or(u, Bool.or(i, False{}))), Bool.or(d, c))):
  match a u i c d:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      h

def look.near(a: Bool, i: Bool, c: Bool, d: Bool, h: Boo.True(Bool.or(a, Bool.or(c, d)))) -> Boo.True(Bool.or(Bool.or(a, Bool.or(i, False{})), Bool.or(d, c))):
  match a i c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      h

def write.far(a: Bool, u: Bool, v: Bool, i: Bool, c: Bool, d: Bool, h: Boo.True(Bool.or(Bool.or(a, v), Bool.or(c, d)))) -> Boo.True(Bool.or(Bool.or(a, Bool.or(u, Bool.or(v, Bool.or(i, False{})))), Bool.or(d, c))):
  match a u v i c d:
    case True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      h

def write.near(a: Bool, i: Bool, v: Bool, c: Bool, d: Bool, h: Boo.True(Bool.or(Bool.or(a, v), Bool.or(c, d)))) -> Boo.True(Bool.or(Bool.or(a, Bool.or(i, Bool.or(v, False{}))), Bool.or(d, c))):
  match a i v c d:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      h

def with.or(g0: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, -x: Bool, -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Bool.or(x, Fun.Ins.has(Gen.ins(g0), s, k))), w: @+c: Nt.Ins -> Boo.True(Bool.or(x, Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(f(c), s, k))) ->
  Boo.True(Fun.Ins.has(Gen.ins(Sl.Gen.with(g0, m, f)), s, k)):
  match g0:
    case Sl.Gen{+c, _}:
      w(c, h)

def or.or(g1: Sl.Gen, g2: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -x: Bool, -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Bool.or(x, Bool.or(Fun.Ins.has(Gen.ins(g1), s, k), Fun.Ins.has(Gen.ins(g2), s, k)))),
  w: @+c: Nt.Ins -> @+d: Nt.Ins -> Boo.True(Bool.or(x, Bool.or(Fun.Ins.has(c, s, k), Fun.Ins.has(d, s, k)))) -> Boo.True(Fun.Ins.has(f(c, d), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Gen.or(g1, g2, f)), s, k)):
  match g1 g2:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      w(c, d, h)

def or3.any(g1: Sl.Gen, g2: Sl.Gen, g3: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, -p: Bool -> Bool -> Bool -> Bool, -s: Nt.Side, -k: Fun.Name(), h: Boo.True(p(Fun.Ins.has(Gen.ins(g1), s, k), Fun.Ins.has(Gen.ins(g2), s, k), Fun.Ins.has(Gen.ins(g3), s, k))),
  w: @+c: Nt.Ins -> @+d: Nt.Ins -> @+e: Nt.Ins -> Boo.True(p(Fun.Ins.has(c, s, k), Fun.Ins.has(d, s, k), Fun.Ins.has(e, s, k))) -> Boo.True(Fun.Ins.has(f(c, d, e), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Gen.or3(g1, g2, g3, f)), s, k)):
  match g1 g2 g3:
    case Sl.Gen{+c, _} Sl.Gen{+d, _} Sl.Gen{+e, _}:
      w(c, d, e, h)

def fields.keep(n: Nat, +j: Fun.Name(), +e: Nt.Exp, +i: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Ins.has(Sl.Ins.fields(n, j, e, i, c), s, k)):
  match n:
    case 0n:
      h
    case 1n+(+p):
      fields.keep(p, j, e, 1n+i, c, s, k, h)

# the case of a constructor
def arm.else(+e0: Nt.Exp, +r: Nat, +j: Fun.Name(), +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Sl.Env -> @+n2: Nat -> Boo.True(Fun.Ins.has(Gen.ins(go(e2, n2)), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Gen.with(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, j, e0, 0n, c))), s, k)):
  with.or(go(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, z => Sl.Ins.fields(r, j, e0, 0n, z), False{}, s, k, w(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), +z => q => fields.keep(r, j, e0, 0n, z, s, k, q))

def with.two(g0: Sl.Gen, -m: Nat, f: Nt.Ins -> Nt.Ins, -g: Nt.Ins -> Nt.Ins, -s: Nt.Side, -k: Fun.Name(), h: Boo.True(Fun.Ins.has(Gen.ins(g0), s, k)), u: @+z: Nt.Ins -> Boo.True(Fun.Ins.has(z, s, k)) -> Boo.True(Fun.Ins.has(f(z), s, k)), w: @+z: Nt.Ins -> Boo.True(Fun.Ins.has(z, s, k)) -> Boo.True(Fun.Ins.has(g(z), s, k))) ->
  Boo.True(Fun.Ins.has(Gen.ins(Sl.Gen.with(Sl.Gen.with(g0, m, f), 0n, g)), s, k)):
  match g0:
    case Sl.Gen{+c, _}:
      w(f(c), u(c, h))

def bind.has(e: Nt.Exp, +n: Nat, -m: Nat, go: Nat -> Nat -> Sl.Gen, f: Nat -> Nat -> Nt.Ins -> Nt.Ins, +s: Nt.Side, +k: Fun.Name(), w: @+l: Nat -> @+n2: Nat -> Boo.True(Fun.Ins.has(Gen.ins(go(l, n2)), s, k)),
  up: @+l: Nat -> @+n2: Nat -> @+z: Nt.Ins -> Boo.True(Fun.Ins.has(z, s, k)) -> Boo.True(Fun.Ins.has(f(l, n2, z), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Exp.bind(e, n, l => n2 => Sl.Gen.with(go(l, n2), m, z => f(l, n2, z)))), s, k)):
  match e:
    case Nt.Exp.loc{+l}:
      with.or(go(l, n), m, z => f(l, n, z), False{}, s, k, w(l, n), +z => q => up(l, n, z, q))
    case Nt.Exp.imm{+a}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.imm{a}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.imm{a}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.reg{+a}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.reg{a}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.reg{a}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.load{+a, +b}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.load{a, b}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.load{a, b}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.field{+a, +b, +c}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.field{a, b, c}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.field{a, b, c}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.byte{+a, +b}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.byte{a, b}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.byte{a, b}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.op{+a, +b, +c}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.op{a, b, c}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.op{a, b, c}, s, k), Fun.Ins.has(z, s, k), q))
    case Nt.Exp.if{+a, +b, +c, +p, +o}:
      with.two(go(n, 1n+n), m, z => f(n, 1n+n, z), z => Nt.Ins.let{Nt.Exp.if{a, b, c, p, o}, z}, s, k, w(n, 1n+n), +z => q => up(n, 1n+n, z, q), +z => q => Boo.or.r(Fun.Exp.has(Nt.Exp.if{a, b, c, p, o}, s, k), Fun.Ins.has(z, s, k), q))

def arm.gen(f: Sl.Fields, t: Sl.Tree, e: Nt.Exp, +r: Nat, +j: Fun.Name(), +n: Nat, +env: Sl.Env, go: Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Sl.Env -> @+n2: Nat -> Boo.True(Fun.Ins.has(Gen.ins(go(e2, n2)), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Arm.gen(f, t, r, j, e, n, env, go)), s, k)):
  match f t e:
    case Sl.Fields.load{} Sl.Tree.node{} +e0:
      bind.has(e0, n, 0n, +l => +n2 => go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2), +l => +n2 => c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, s, k,
        +l => +n2 => w(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2), +l => +n2 => +z => q => q)
    case Sl.Fields.load{} Sl.Tree.leaf{} +e0:
      bind.has(e0, n, Sl.Row.most(), +l => +n2 => go(Sl.Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2), +l => +n2 => c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, s, k,
        +l => +n2 => w(Sl.Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2), +l => +n2 => +z => q => q)
    case Sl.Fields.let{} Sl.Tree.node{} +e0:
      bind.has(e0, n, 0n, +l => +n2 => go(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2), +l => +n2 => c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}, s, k,
        +l => +n2 => w(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2), +l => +n2 => +z => q => q)
    case Sl.Fields.let{} Sl.Tree.leaf{} +e0:
      bind.has(e0, n, Sl.Row.most(), +l => +n2 => go(Sl.Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2), +l => +n2 => c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}, s, k,
        +l => +n2 => w(Sl.Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2), +l => +n2 => +z => q => q)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.loc{+l}:
      w(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.imm{+a}:
      arm.else(Nt.Exp.imm{a}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.reg{+a}:
      arm.else(Nt.Exp.reg{a}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.load{+a, +b}:
      arm.else(Nt.Exp.load{a, b}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.field{+a, +b, +c}:
      arm.else(Nt.Exp.field{a, b, c}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.byte{+a, +b}:
      arm.else(Nt.Exp.byte{a, b}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.op{+a, +b, +c}:
      arm.else(Nt.Exp.op{a, b, c}, r, j, n, env, go, s, k, w)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.if{+a, +b, +c, +p, +o}:
      arm.else(Nt.Exp.if{a, b, c, p, o}, r, j, n, env, go, s, k, w)
    case Sl.Fields.let{} Sl.Tree.none{} +e0:
      arm.else(e0, r, j, n, env, go, s, k, w)

def exp.seen(t: Sl.Tree, +e: Nt.Exp, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Exp.has(e, s, k))) -> Boo.True(Fun.Exp.has(Sl.Exp.seen(t, e), s, k)):
  match t:
    case Sl.Tree.none{}:
      h
    case Sl.Tree.leaf{}:
      h
    case Sl.Tree.node{}:
      h

# a code with a name is not stuck
def stuck.no(o: Fl.Code, -b: Bool, -x: Bool, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Code.has(o, s, k)), i: Boo.True(x)) -> Boo.True(Bool.and(Bool.not(Bool.and(Sl.Code.is_stuck(o), b)), x)):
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
      K.ff(Boo.True(Bool.and(Bool.not(Bool.and(True{}, b)), x)), h)

def arm.ins(only: Bool, +j: Fun.Name(), +n: Nat, +e: Nt.Exp, +c1: Nt.Ins, +c2: Nt.Ins, +c3: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Bool.or(Fun.Exp.has(e, s, k), Bool.or(Fun.Ins.has(c1, s, k), Bool.or(Bool.and(Bool.not(only), Fun.Ins.has(c2, s, k)), Fun.Ins.has(c3, s, k)))))) -> Boo.True(Fun.Ins.has(Sl.Arm.ins(only, j, n, e, c1, c2, c3), s, k)):
  match only:
    case True{}:
      h
    case False{}:
      +x = Fun.Exp.has(e, s, k)
      +p = Fun.Ins.has(c1, s, k)
      +q = Fun.Ins.has(c2, s, k)
      +r = Fun.Ins.has(c3, s, k)
      Boo.or.map(x, Bool.or(p, Bool.or(q, r)), x, Bool.or(Bool.or(x, Bool.or(p, q)), r), h, y => y, y => Boo.or.map(Bool.or(p, q), r, Bool.or(x, Bool.or(p, q)), r, assoc(p, q, r, y), z => Boo.or.r(x, Bool.or(p, q), z), z => z))

# the word of an atom in a local
def exp.local(e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> Boo.True(Fun.Ins.has(Gen.ins(go(e2, env2, n2)), s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Exp.local(e, i, env, n, go)), s, k)):
  match e:
    case Nt.Exp.load{+x, +j}:
      with.or(go(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, z => Nt.Ins.let{Nt.Exp.load{x, j}, z}, False{}, s, k, w(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), +z => q => q)
    case Nt.Exp.imm{+a}:
      w(Nt.Exp.imm{a}, env, n)
    case Nt.Exp.loc{+a}:
      w(Nt.Exp.loc{a}, env, n)
    case Nt.Exp.reg{+a}:
      w(Nt.Exp.reg{a}, env, n)
    case Nt.Exp.field{+a, +b, +c}:
      w(Nt.Exp.field{a, b, c}, env, n)
    case Nt.Exp.byte{+a, +b}:
      w(Nt.Exp.byte{a, b}, env, n)
    case Nt.Exp.op{+a, +b, +c}:
      w(Nt.Exp.op{a, b, c}, env, n)
    case Nt.Exp.if{+a, +b, +c, +p, +o}:
      w(Nt.Exp.if{a, b, c, p, o}, env, n)

def local.has(a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen, +s: Nt.Side, +k: Fun.Name(), w: @+e: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> @x: (@q: Boo.True(Atom.has(a, s, k)) -> Boo.True(Fun.Exp.has(e, s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(go(e, env2, n2)), s, k))) ->
  Boo.True(Fun.Ins.has(Gen.ins(Sl.Atom.local(a, env, n, go)), s, k)):
  match a:
    case Fl.Atom.loc{+i}:
      exp.local(Sl.Env.at(env, i), i, env, n, go, s, k, +e2 => +env2 => +n2 => w(e2, env2, n2, q => K.ff(Boo.True(Fun.Exp.has(e2, s, k)), q)))
    case Fl.Atom.imm{+v}:
      w(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, q => q)

# FACT: the instructions of a code name what it names. fr: the frame
def gen.has(c: Fl.Code, +env: Sl.Env, +fr: Nt.Exp, +n: Nat, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Code.has(c, s, k))) -> Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(c, env, fr, n)), s, k)):
  match c:
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      Boo.or.case(Op.has(Fl.Op.whole{x}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.whole{x}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n), 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.whole{x}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n), 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n, s, k, q), +z => y => op.keep(Fl.Op.whole{x}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.whole{+x}, +d}:
      Boo.or.case(Op.has(Fl.Op.whole{x}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.whole{x}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n), 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.whole{x}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n), 2n, z => Sl.Whole.ins(Sl.Atom.exp(env, x), n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), fr, 2n+n, s, k, q), +z => y => op.keep(Fl.Op.whole{x}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.tup{+q_o, +a_o, +b_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.tup{q_o, a_o, b_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q_o, a_o, b_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), z => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.tup{q_o, a_o, b_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.tup{q_o, a_o, b_o}), z => Sl.Op.ins(Fl.Op.tup{q_o, a_o, b_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.tup{q_o, a_o, b_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.con{+a_o, +b_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.con{a_o, b_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a_o, b_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), z => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.con{a_o, b_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.con{a_o, b_o}), z => Sl.Op.ins(Fl.Op.con{a_o, b_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.con{a_o, b_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.ctor{+k_o, +as_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.ctor{k_o, as_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.ctor{k_o, as_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), z => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.ctor{k_o, as_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.ctor{k_o, as_o}), z => Sl.Op.ins(Fl.Op.ctor{k_o, as_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.ctor{k_o, as_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.fun{+f_o, +as_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.fun{f_o, as_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.fun{f_o, as_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), z => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.fun{f_o, as_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.fun{f_o, as_o}), z => Sl.Op.ins(Fl.Op.fun{f_o, as_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.fun{f_o, as_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.exp{+f_o, +as_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.exp{f_o, as_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.exp{f_o, as_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), z => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.exp{f_o, as_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.exp{f_o, as_o}), z => Sl.Op.ins(Fl.Op.exp{f_o, as_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.exp{f_o, as_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.prim{+p_o, +a_o, +b_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.prim{p_o, a_o, b_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.prim{p_o, a_o, b_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), z => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.prim{p_o, a_o, b_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.prim{p_o, a_o, b_o}), z => Sl.Op.ins(Fl.Op.prim{p_o, a_o, b_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.prim{p_o, a_o, b_o}, env, n, z, s, k, y)))
    case Fl.Code.op{Fl.Op.pick{+r_o, +a_o, +b_o, +x_o, +y_o}, +d}:
      Boo.or.case(Op.has(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, s, k), Code.has(d, s, k), Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.op{Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, d}, env, fr, n)), s, k)), g,
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), z => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, z), True{}, s, k, {==}, +z => y => op.has(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, z, s, k, q)),
        q => with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Op.room(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}), z => Sl.Op.ins(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, z), False{}, s, k, gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q), +z => y => op.keep(Fl.Op.pick{r_o, a_o, b_o, x_o, y_o}, env, n, z, s, k, y)))
    case Fl.Code.push{+f, +as, +d}:
      +w = Nat.add(2n, List.length(&2, Fl.Atom, as))
      with.or(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n), w, z => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{w, f}}, Con{fr, Sl.Atom.exps(env, as)}}, z}, Bool.or(Fun.Fn.is(f, s, k), Bool.or(Fun.Exp.has(fr, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k))), s, k,
        Boo.or.map(Bool.or(Fun.Fn.is(f, s, k), Atoms.has(as, s, k)), Code.has(d, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Fun.Exp.has(fr, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k))), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, env, Nt.Exp.loc{n}, 1n+n)), s, k), assoc(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Code.has(d, s, k), g), q => Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Bool.or(Fun.Exp.has(fr, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k)), q, y => y, y => Boo.or.r(Fun.Exp.has(fr, s, k), Fun.Exps.has(Sl.Atom.exps(env, as), s, k), atoms.exps(as, env, s, k, y))), q => gen.has(d, env, Nt.Exp.loc{n}, 1n+n, s, k, q)), +z => q => q)
    case Fl.Code.open{+a, +d}:
      with.or(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), fr, 2n+n), 0n, z => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, a)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, a)], z}}, Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), fr, 2n+n)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), fr, 2n+n, s, k, q)), +z => q => Boo.or.r(Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Bool.or(Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(z, s, k)), q))
    case Fl.Code.split{+b, +a, +d}:
      with.or(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n), Fl.Split.room(), z => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(b), Nt.Exp.loc{n}, Sl.Exp.any(), z, Sl.Ins.stuck()}), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n, s, k, q)), +z => q => Boo.or.map(Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(z, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.unpair{+a, +d}:
      with.or(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), fr, 2n+n), Fl.Split.room(), z => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), z}), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), fr, 2n+n)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env), fr, 2n+n, s, k, q)), +z => q => q)
    case Fl.Code.pair{+b, +a, +d}:
      with.or(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n), 0n, z => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(b), Nt.Exp.loc{n}, Sl.Exp.any(), z, Sl.Ins.stuck()}}, Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n)), s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), fr, 1n+n, s, k, q)), +z => q => Boo.or.map(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(z, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.data{+a, +d}:
      with.or(Sl.Code.gen(d, env, fr, n), 0n, z => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), z, Sl.Ins.stuck()}, Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, env, fr, n)), s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, env, fr, n, s, k, q)), +z => q => Boo.or.map(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(z, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.rfl{+a, +d}:
      with.or(Sl.Code.gen(d, env, fr, n), 0n, z => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), z, Sl.Ins.stuck()}, Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, env, fr, n)), s, k), g, q => atom.exp(a, env, s, k, q), q => gen.has(d, env, fr, n, s, k, q)), +z => q => Boo.or.map(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Ins.has(z, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(z, s, k), False{}), q, y => y, y => Boo.or.l(Fun.Ins.has(z, s, k), False{}, y)))
    case Fl.Code.norm{+a, +d}:
      with.or(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Fl.Norm.room(), z => Sl.Ins.norm(Sl.Atom.exp(env, a), z), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Code.has(d, s, k), Fun.Exps.has([Sl.Atom.exp(env, a)], s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), g, q => one.exp(env, a, s, k, q), q => gen.has(d, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, q)), +z => q => q)
    case Fl.Code.mat{+a, +j, +h, +m}:
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.lab{j}, Sl.Atom.exp(env, a), Sl.Exp.any(), c1, Nt.Ins.if{Nt.Test.is_lab{}, Sl.Atom.exp(env, a), Sl.Exp.any(), c2, Sl.Ins.stuck()}}, Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env, fr, n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env, fr, n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k), q, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y))),
        +c1 => +c2 => q => Boo.or.map(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k)), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c1, s, k), Bool.or(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c2, s, k), False{}))), q, y => y, y => Boo.or.map(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), Fun.Ins.has(c1, s, k), Bool.or(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c2, s, k), False{})), y, x => x, x => Boo.or.r(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c2, s, k), False{}), Boo.or.l(Fun.Ins.has(c2, s, k), False{}, x)))))
    case Fl.Code.more{+a, +h, +m}:
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), c2, c1}, Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env, fr, n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env, fr, n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k), q, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y))),
        +c1 => +c2 => q => Boo.or.map(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k)), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c2, s, k), Fun.Ins.has(c1, s, k)), q, y => y, y => swap(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), y)))
    case Fl.Code.test{+l, +a, +b, +h, +m}:
      or.or(Sl.Code.gen(h, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => Nt.Ins.if{Nt.Test.rel{l}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), c1, c2}, False{}, s, k, Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env, fr, n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k), g, y => gen.has(h, env, fr, n, s, k, y), y => gen.has(m, env, fr, n, s, k, y)),
        +c1 => +c2 => q => Boo.or.r(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k)), q))
    case Fl.Code.len{+a, +h, +m}:
      or.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}), Fun.Exps.has([Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}], s, k), s, k, Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Fun.Exps.has([Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}], s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k)), g, q => Boo.or.l(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Exp.has(Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}, s, k), False{}), atom.exp(a, env, s, k, q)), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k), q, y => gen.has(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => q => Boo.or.map(Fun.Exps.has([Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}], s, k), Bool.or(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k)), Fun.Exps.has([Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(Fl.Val.u32{1})}], s, k), Bool.or(Fun.Ins.has(c2, s, k), Fun.Ins.has(c1, s, k)), q, y => y, y => swap(Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), y)))
    case Fl.Code.at{+a, +u, +i, +h, +m}:
      with.or(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Look.call(u, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1})), Sl.Row.most(), d => d, False{}, s, k, or.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Look.call(u, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), s, k, Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k)), g, q => atom.exp(a, env, s, k, q), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k), q, y => gen.has(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => +q => Ac.look(u, z => Boo.True(Fun.Ins.has(z, s, k)), env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}, look.far(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, u), s, k), Fun.Exp.has(Sl.Atom.exp(env, i), s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q), look.near(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, i), s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q))), +z => q => q)
    case Fl.Code.put{+a, +u, +i, +v, +h, +m}:
      with.or(Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Write.call(u, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1})), Fl.Put.room(), d => d, False{}, s, k, or.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n), Sl.Code.gen(m, env, fr, 1n+n), c1 => c2 => Sl.Write.call(u, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}), Bool.or(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, v), s, k)), s, k, Boo.or.map(Bool.or(Atom.has(a, s, k), Atom.has(v, s, k)), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Bool.or(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, v), s, k)), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k)), assoc(Atom.has(a, s, k), Atom.has(v, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), g), q => Boo.or.map(Atom.has(a, s, k), Atom.has(v, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, v), s, k), q, q => atom.exp(a, env, s, k, q), q => atom.exp(v, env, s, k, q)), q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, 1n+n)), s, k), q, y => gen.has(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), fr, 1n+n, s, k, y), y => gen.has(m, env, fr, 1n+n, s, k, y))),
        +c1 => +c2 => +q => Ac.write(u, z => Boo.True(Fun.Ins.has(z, s, k)), env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), c2, c1}, write.far(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, u), s, k), Fun.Exp.has(Sl.Atom.exp(env, v), s, k), Fun.Exp.has(Sl.Atom.exp(env, i), s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q), write.near(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, i), s, k), Fun.Exp.has(Sl.Atom.exp(env, v), s, k), Fun.Ins.has(c1, s, k), Fun.Ins.has(c2, s, k), q))), +z => q => q)
    case Fl.Code.num{+t, +a, +h, +m}:
      local.has(a, env, n, +e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, fr, n2), Sl.Code.gen(m, env2, fr, n2), c1 => c2 => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), c1, c2}), s, k,
        +e => +env2 => +n2 => x => or.or(Sl.Code.gen(h, env2, fr, n2), Sl.Code.gen(m, env2, fr, n2), c1 => c2 => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), c1, c2}, Fun.Exp.has(e, s, k), s, k, Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Code.has(m, s, k)), Fun.Exp.has(e, s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env2, fr, n2)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env2, fr, n2)), s, k)), g, x, q => Boo.or.map(Code.has(h, s, k), Code.has(m, s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(h, env2, fr, n2)), s, k), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env2, fr, n2)), s, k), q, y => gen.has(h, env2, fr, n2, s, k, y), y => gen.has(m, env2, fr, n2, s, k, y))),
        +c1 => +c2 => q => q))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m}:
      or3.any(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2)), Sl.Code.gen(o, env, fr, n), Sl.Code.gen(m, env, fr, n), c1 => c2 => c3 => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), c1, c2, c3), x => y => z => Bool.or(Fun.Exp.has(Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), s, k), Bool.or(x, Bool.or(Bool.and(Bool.not(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r)), y), z))), s, k,
        Boo.or.map(Atom.has(a, s, k), Bool.or(Code.has(h, s, k), Bool.or(Code.has(o, s, k), Code.has(m, s, k))), Fun.Exp.has(Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), s, k), Bool.or(Fun.Ins.has(Gen.ins(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2))), s, k), Bool.or(Bool.and(Bool.not(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r)), Fun.Ins.has(Gen.ins(Sl.Code.gen(o, env, fr, n)), s, k)), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k))), g, q => exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a), s, k, atom.exp(a, env, s, k, q)), q => Boo.or.map(Code.has(h, s, k), Bool.or(Code.has(o, s, k), Code.has(m, s, k)), Fun.Ins.has(Gen.ins(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, a), n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2))), s, k), Bool.or(Bool.and(Bool.not(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r)), Fun.Ins.has(Gen.ins(Sl.Code.gen(o, env, fr, n)), s, k)), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k)), q, y => arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), Sl.Atom.exp(env, a), r, j, n, env, e2 => n2 => Sl.Code.gen(h, e2, fr, n2), s, k, +e2 => +n2 => gen.has(h, e2, fr, n2, s, k, y)), y => Boo.or.map(Code.has(o, s, k), Code.has(m, s, k), Bool.and(Bool.not(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r)), Fun.Ins.has(Gen.ins(Sl.Code.gen(o, env, fr, n)), s, k)), Fun.Ins.has(Gen.ins(Sl.Code.gen(m, env, fr, n)), s, k), y, +x => stuck.no(o, Sl.Code.is_without(Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), m, a, j, r), Fun.Ins.has(Gen.ins(Sl.Code.gen(o, env, fr, n)), s, k), s, k, x, gen.has(o, env, fr, n, s, k, x)), x => gen.has(m, env, fr, n, s, k, x)))),
        +c1 => +c2 => +c3 => q => arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, a)), c1, c2, c3, s, k, q))
    case Fl.Code.ret{+a}:
      Boo.or.l(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Exp.has(fr, s, k), False{}), atom.exp(a, env, s, k, g))
    case Fl.Code.eval{+a}:
      Boo.or.l(Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Ins.has(Sl.Ins.give(Sl.Atom.exp(env, a), fr), s, k), Fun.Ins.has(Nt.Ins.if{Nt.Test.exp{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(Sl.Atom.exp(env, a)), [Sl.Atom.exp(env, a), fr]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [Sl.Atom.exp(env, a), fr]}}, s, k)), atom.exp(a, env, s, k, g))
    case Fl.Code.app{+d, +a, +b}:
      app.has(Sl.Atom.exp(env, a), d, Sl.Atom.exp(env, b), fr, s, k, Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Fun.Exp.has(Sl.Atom.exp(env, b), s, k), g, q => atom.exp(a, env, s, k, q), q => atom.exp(b, env, s, k, q)))
    case Fl.Code.apply{+t, +a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Fun.Exp.has(Sl.Atom.exp(env, a), s, k), Bool.or(Fun.Exp.has(Sl.Atom.exp(env, b), s, k), Bool.or(Fun.Exp.has(fr, s, k), False{})), g, q => atom.exp(a, env, s, k, q), q => Boo.or.l(Fun.Exp.has(Sl.Atom.exp(env, b), s, k), Bool.or(Fun.Exp.has(fr, s, k), False{}), atom.exp(b, env, s, k, q)))
    case Fl.Code.jump{+f, +as}:
      Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Fun.Exps.has(Sl.Atom.exps.then(env, as, [fr]), s, k), g, q => q, q => exps.app(Sl.Atom.exps(env, as), [fr], s, k, atoms.exps(as, env, s, k, q)))
    case Fl.Code.min{+a, +b}:
      Boo.or.l(Fun.Exps.has([Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], s, k), Fun.Ins.has(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n}, fr)}, s, k), two.exps(env, a, b, s, k, g))
    case Fl.Code.stuck{}:
      K.ff(Boo.True(Fun.Ins.has(Gen.ins(Sl.Code.gen(Fl.Code.stuck{}, env, fr, n)), s, k)), g)

# Functions
# ---------

def fun.of(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(c, s, k))) -> Boo.True(Fun.Fun.has(Sl.Fun.of(m, f, n, c), s, k)):
  match m:
    case 0n:
      h
    case 1n+(+p):
      Boo.or.r(Fun.Ins.has(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, s, k), Fun.Ins.has(c, s, k), h)

def gen.fun(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(Gen.ins(g), s, k))) -> Boo.True(Fun.Fun.has(Sl.Gen.fun(g, f, n), s, k)):
  match g:
    case Sl.Gen{+c, +m}:
      fun.of(m, f, n, c, s, k, h)

def way.has(w: Fl.Way, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Code.has(c, s, k))) -> Boo.True(Fun.Fun.has(Sl.Block.fun(Fl.Block{f, w, n, c}), s, k)):
  match w:
    case Fl.Way.run{}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      gen.fun(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), f, 1n+n, s, k, gen.has(c, env, Nt.Exp.loc{n}, 1n+n, s, k, h))
    case Fl.Way.fun{+d}:
      +env = Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n))
      gen.fun(Sl.Code.gen(c, env, Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), s, k, gen.has(c, env, Nt.Exp.loc{2n}, Sl.Fun.words(d), s, k, h))
    case Fl.Way.exp{}:
      +env = Sl.Env.of(Sl.Exp.loads(n, 0n, 1n))
      gen.fun(Sl.Code.gen(c, env, Nt.Exp.loc{1n}, 2n), f, 2n, s, k, gen.has(c, env, Nt.Exp.loc{1n}, 2n, s, k, h))
    case Fl.Way.frame{}:
      +env = Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n))
      gen.fun(Sl.Code.gen(c, env, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, s, k, gen.has(c, env, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, s, k, h))

# the step of Array.new keeps the names of the code after it
def gen.two(g1: Sl.Gen, g2: Sl.Gen, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Fun.Ins.has(Gen.ins(g1), s, k))) -> Boo.True(Fun.Fun.has(Sl.Gen.fun(Sl.Gen.or(g1, g2, i => j => Sl.New.fast(i, j)), f, n), s, k)):
  match g1 g2:
    case Sl.Gen{+c, +m} Sl.Gen{+d, +l}:
      fun.of(Nat.max(m, l), f, n, Sl.New.fast(c, d), s, k, Boo.or.l(Fun.Ins.has(c, s, k), Bool.or(Fun.Ins.has(d, s, k), False{}), h))

def or.none(a: Bool, h: Boo.True(Bool.or(a, False{}))) -> Boo.True(a):
  match a:
    case True{}:
      h
    case False{}:
      h

def fast.has(b: Fl.Block, +s: Nt.Side, +k: Fun.Name(), +h: Boo.True(Blocks.has([b], s, k))) -> Boo.True(Fun.Fun.has(Sl.Fun.fast(b), s, k)):
  match b:
    case Fl.Block{+f, _, +n, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      gen.two(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), f, 1n+n, s, k, gen.has(c, env, Nt.Exp.loc{n}, 1n+n, s, k, or.none(Code.has(c, s, k), h)))

def block.has(b: Fl.Block, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Blocks.has([b], s, k))) -> Boo.True(Fun.Fun.has(Sl.Block.fun(b), s, k)):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      way.has(w, f, n, c, s, k, or.none(Code.has(c, s, k), h))

def made.has(t: Sl.Walk, +b: Fl.Block, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Blocks.has([b], s, k))) -> Boo.True(Fun.Fun.has(Sl.Fun.walk(t, b), s, k)):
  match t:
    case Sl.Walk.new{_, _}:
      fast.has(b, s, k, g)
    case Sl.Walk.size{_, _}:
      block.has(b, s, k, g)
    case Sl.Walk.get{_, _}:
      block.has(b, s, k, g)
    case Sl.Walk.set{_, _}:
      block.has(b, s, k, g)
    case Sl.Walk.none{}:
      block.has(b, s, k, g)

def one.has(b: Fl.Block, +rest: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Blocks.has(Con{b, rest}, s, k))) -> Boo.True(Bool.or(Blocks.has([b], s, k), Blocks.has(rest, s, k))):
  match b:
    case Fl.Block{_, _, _, +c}:
      Boo.or.map(Code.has(c, s, k), Blocks.has(rest, s, k), Bool.or(Code.has(c, s, k), False{}), Blocks.has(rest, s, k), h, q => Boo.or.l(Code.has(c, s, k), False{}, q), q => q)

def walk.has(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Blocks.has(bs, s, k))) -> Boo.True(Fun.Funs.has(Sl.Funs.walk(bs, h, all), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{+b, +r}:
      Boo.or.map(Blocks.has([b], s, k), Blocks.has(r, s, k), Fun.Fun.has(Sl.Fun.walk(Sl.Walk.of(h, all, b), b), s, k), Fun.Funs.has(Sl.Funs.walk(r, h, all), s, k), one.has(b, r, s, k, g), z => made.has(Sl.Walk.of(h, all, b), b, s, k, z), z => walk.has(r, h, all, s, k, z))

def each.has(bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Blocks.has(bs, s, k))) -> Boo.True(Fun.Funs.has(Sl.Blocks.each(bs), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{+b, +r}:
      Boo.or.map(Blocks.has([b], s, k), Blocks.has(r, s, k), Fun.Fun.has(Sl.Block.fun(b), s, k), Fun.Funs.has(Sl.Blocks.each(r), s, k), one.has(b, r, s, k, g), z => block.has(b, s, k, z), z => each.has(r, s, k, z))

def funs.has(open: Bool, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Blocks.has(bs, s, k))) -> Boo.True(Fun.Funs.has(Sl.Funs.if(open, bs), s, k)):
  match open:
    case True{}:
      walk.has(bs, Sl.Blocks.home(bs), bs, s, k, g)
    case False{}:
      each.has(bs, s, k, g)

# FACT: the functions of blocks name what the blocks name
def sel.has(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Blocks.has(bs, s, k))) -> Boo.True(Fun.Funs.has(Sl.Blocks.sel(bs), s, k)):
  funs.has(Sl.Blocks.are_open(bs), bs, s, k, h)

# The functions themselves
# ------------------------

def of.is(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Fun.of(m, f, n, c), s, k) == Fun.Fn.is(f, s, k) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def gen.is(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Gen.fun(g, f, n), s, k) == Fun.Fn.is(f, s, k) : Bool}:
  match g:
    case Sl.Gen{+c, +m}:
      of.is(m, f, n, c, s, k)

def Block.is(b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match b:
    case Fl.Block{f, _, _, _}:
      Fun.Fn.is(f, s, k)

def block.is(b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Block.fun(b), s, k) == Block.is(b, s, k) : Bool}:
  match b:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n, s, k)
    case Fl.Block{+f, Fl.Way.fun{+d}, +n, +c}:
      gen.is(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, Sl.Fun.words(d)), f, Sl.Fun.words(d), s, k)
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Sl.Env.of(Sl.Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n, s, k)
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      gen.is(Sl.Code.gen(c, Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, s, k)

def fast.is(b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Fun.fast(b), s, k) == Block.is(b, s, k) : Bool}:
  match b:
    case Fl.Block{+f, _, +n, +c}:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      gen.is(Sl.Gen.or(Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Sl.Code.gen(c, env, Nt.Exp.loc{n}, 2n+n), i => j => Sl.New.fast(i, j)), f, 1n+n, s, k)

def made.is(t: Sl.Walk, +b: Fl.Block, +s: Nt.Side, +k: Fun.Name()) -> {Fun.Fun.is(Sl.Fun.walk(t, b), s, k) == Block.is(b, s, k) : Bool}:
  match t:
    case Sl.Walk.new{_, _}:
      fast.is(b, s, k)
    case Sl.Walk.size{_, _}:
      block.is(b, s, k)
    case Sl.Walk.get{_, _}:
      block.is(b, s, k)
    case Sl.Walk.set{_, _}:
      block.is(b, s, k)
    case Sl.Walk.none{}:
      block.is(b, s, k)

def home.is(h: Nt.Home, +u: Nat) -> {h == Bp.Fn.home(Nt.Home.fn(h, u)) : Nt.Home}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

# a block of the home h is not one of another home
def block.other(b: Fl.Block, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), e: Boo.True(Fl.Block.is_at(b, Nt.Home.fn(h, u))), ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> {Block.is(b, s, k) == False{} : Bool}:
  match b:
    case Fl.Block{+f, _, _, _}:
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), Sam.fn.eq(f, Nt.Home.fn(h, u), e)) : {Fun.Fn.is(_, s, k) == False{} : Bool}
      %home.is(h, u) : {Nt.Home.is_eq(_, Nt.Home.def{s, k}) == False{} : Bool}
      ne

def walk.apart(bs: List<&2, Fl.Block>, +g: Nt.Home, +all: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Funs.walk(bs, g, all), s, k):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (Equal.trans(Bool, Fun.Fun.is(Sl.Fun.walk(Sl.Walk.of(g, all, b), b), s, k), Block.is(b, s, k), False{}, made.is(Sl.Walk.of(g, all, b), b, s, k), block.other(b, h, u, s, k, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(r, h, 1n+u), e), ne)),
        walk.apart(r, g, all, h, 1n+u, s, k, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(r, h, 1n+u), e), ne))

def each.apart(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Blocks.each(bs), s, k):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (Equal.trans(Bool, Fun.Fun.is(Sl.Block.fun(b), s, k), Block.is(b, s, k), False{}, block.is(b, s, k), block.other(b, h, u, s, k, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(r, h, 1n+u), e), ne)),
        each.apart(r, h, 1n+u, s, k, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(r, h, 1n+u), e), ne))

def if.apart(open: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Funs.if(open, bs), s, k):
  match open:
    case True{}:
      walk.apart(bs, Sl.Blocks.home(bs), bs, h, u, s, k, e, ne)
    case False{}:
      each.apart(bs, h, u, s, k, e, ne)

# FACT: no function of the home h is one of another home
def sel.apart(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Blocks.sel(bs), s, k):
  if.apart(Sl.Blocks.are_open(bs), bs, h, u, s, k, e, ne)
