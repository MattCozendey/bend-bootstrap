# Drive, codes: values that K evaluates at once
# =============================================

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
# the laws of other packages that the proofs use are filled in these files
import ./val_num.bend as Vn

# a def as a value is a function
def glo.use(m: Maybe<&2, Cd.Def>, -G: Cd.Val -> Type, -v: Cd.Val, h: R.Is(Cd.Val.glo(m), v), f: @+k: List<&2, Word(8n)> -> @+d: Bool -> G(Cd.Val.pap{k, d, Cd.Val.nil{}})) -> G(v):
  match m:
    case Some{Cd.Def.fun{+k, +d, _}}:
      Sy.is.use(Cd.Val.pap{k, d, Cd.Val.nil{}}, G, v, h, f(k, d))
    case Some{Cd.Def.run{_, _}}:
      Sy.no.use(G(v), v, h)
    case None{}:
      Sy.no.use(G(v), v, h)

# the constant u, which is no thunk: K gives its value
def imm.ends(u: Fl.Val, +kd: List<&2, Cd.Def>, +a: Cd.Atom, +E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +d: R.Is(Cd.Atom.val(kd, E, a), v), b: R.Is(D.Imm.den(kd, u), v), w: R.True(Ks.Val.is_term(v)), z: {Dr.Val.is_thunk(u) == False{} : Bool}) ->
  Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs):
  match u:
    case Fl.Val.lab{+k}:
      Sy.is.use(Cd.Val.lab{k}, z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.leaf(kd, a, E, fs, Cd.Val.lab{k}, d, {==}))(d)
    case Fl.Val.rfl{}:
      Sy.is.use(Cd.Val.rfl{}, z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.leaf(kd, a, E, fs, Cd.Val.rfl{}, d, {==}))(d)
    case Fl.Val.opq{}:
      Sy.is.use(Cd.Val.opq{}, z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.leaf(kd, a, E, fs, Cd.Val.opq{}, d, {==}))(d)
    case Fl.Val.nat{+n}:
      Sy.is.use(D.K.nat(n), z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.run(D.K.nat(n), kd, a, E, fs, V.num.data(Nt.Number.nat{n}), d))(d)
    case Fl.Val.u32{+n}:
      Sy.is.use(D.K.u32(n), z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.run(D.K.u32(n), kd, a, E, fs, V.num.data(Nt.Number.u32{n}), d))(d)
    case Fl.Val.word{+n, +w0}:
      Sy.is.use(D.K.word(n, w0), z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.run(D.K.word(n, w0), kd, a, E, fs, V.num.data(Nt.Number.word{n, w0}), d))(d)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      Sy.is.use(D.K.ctor(k, Cd.Val.nil{}), z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, d => Ru.eval.run(D.K.ctor(k, Cd.Val.nil{}), kd, a, E, fs, {==}, d))(d)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +k, 0n}, Fl.Val.nil{}}:
      glo.use(Cd.Def.find(kd, k), z => @+d: R.Is(Cd.Atom.val(kd, E, a), z) -> Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, z, fs), v, b, k => e => d => Ru.eval.leaf(kd, a, E, fs, Cd.Val.pap{k, e, Cd.Val.nil{}}, d, {==}))(d)
    case Fl.Val.exp{_, _}:
      K.ft(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), z)
    case Fl.Val.nil{}:
      K.ff(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), Sy.is.use(Cd.Val.nil{}, z => @w: R.True(Ks.Val.is_term(z)) -> {False{} == True{} : Bool}, v, b, w => w)(w))
    case Fl.Val.tup{_, _, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.odd{_}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.con{_, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.lab{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.rfl{}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.opq{}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.tup{_, _, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.ctor{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.nat{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.u32{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.word{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.odd{_}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.fun{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.exp{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.con{_, _}}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 1n+_}, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.tree{}, _, _}, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.call{}, _, _}, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
    case Fl.Val.fun{Nt.Fn.rt{_}, _}:
      Sy.no.use(Ru.Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs), v, b)
