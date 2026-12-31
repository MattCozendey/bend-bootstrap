# roles: the homes of the main are valid
# ======================================
#
# Each function of a home has its sites in the main (valid_site.bend).

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ./valid_grow.bend as G
import ./valid_need.bend as N
import ./valid_role.bend as R
import ./valid_site.bend as Si
import ./valid_sited.bend as Sd
import ./valid_sub.bend as S

def Parts() -> Data:
  List<&2, Nt.Part>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Hs(h: Ma.Homes) -> Parts():
  match h:
    case Ma.Homes{hs, _}:
      hs

def Bs(h: Ma.Homes) -> Bls():
  match h:
    case Ma.Homes{_, bs}:
      bs

def con.hs(+p: Nt.Part, +cs: Cuts(), more: Ma.Homes) -> {Hs(Ma.Homes.con(p, cs, more)) == Con{p, Hs(more)} : Parts()}:
  match more:
    case Ma.Homes{+hs, +bs}:
      {==}

def con.bs(+p: Nt.Part, +cs: Cuts(), more: Ma.Homes) -> {Bs(Ma.Homes.con(p, cs, more)) == List.append(&2, Fl.Block, Cu.Cuts.blocks(cs), Bs(more)) : Bls()}:
  match more:
    case Ma.Homes{+hs, +bs}:
      {==}

def parts.eq(~limits: Cfg.Limits, h: Ma.Homes, +f: Nt.Fun) -> {Ma.Homes.parts(h, f) == Cu.Homes.role(Hs(h), Bs(h), f) : Parts()}:
  match h:
    case Ma.Homes{+hs, +bs}:
      {==}

def Sited(+h: Nt.Home, +xs: List<&2, Nt.Fun>, +b: Nat, +n: Nat, +ws: List<&2, Ma.Waiter>) -> List<&2, Nt.Fun>:
  Ma.Sited.all(Ma.Funs.site(xs, h, R.Len(xs), b, n, ws))

# the homes with their sites. u: the number of the first cut
def Sites(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> Parts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{+h, +bs}, rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      Con{Nt.Part{h, Sited(h, Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))}, Sites(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), b, n, ns)}

def sites.eq(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> {Hs(Ma.Parts.role(~limits, ps, u, Ma.Role{b, n, ns})) == Sites(~limits, ps, u, b, n, ns) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      +p = {Nt.Part{h, Sited(h, Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))} : Nt.Part}
      +v = Nat.add(List.length(&2, Cu.Cut, cs), u)
      +more = Ma.Parts.role(~limits, rest, v, Ma.Role{b, n, ns})
      Equal.trans(Parts(), Hs(Ma.Homes.con(p, cs, more)), Con{p, Hs(more)}, Con{p, Sites(~limits, rest, v, b, n, ns)}, con.hs(p, cs, more), Equal.cong(Parts(), Parts(), r => Con{p, r}, Hs(more), Sites(~limits, rest, v, b, n, ns), sites.eq(~limits, rest, v, b, n, ns)))

def blocks.app(cs: Cuts(), +ds: Cuts()) -> {Cu.Cuts.blocks(List.append(&2, Cu.Cut, cs, ds)) == List.append(&2, Fl.Block, Cu.Cuts.blocks(cs), Cu.Cuts.blocks(ds)) : Bls()}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cu.Cut{_, _, _, +b}, +rest}:
      Equal.cong(Bls(), Bls(), r => Con{b, r}, Cu.Cuts.blocks(List.append(&2, Cu.Cut, rest, ds)), List.append(&2, Fl.Block, Cu.Cuts.blocks(rest), Cu.Cuts.blocks(ds)), blocks.app(rest, ds))

def blocks.eq(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> {Bs(Ma.Parts.role(~limits, ps, u, Ma.Role{b, n, ns})) == Cu.Cuts.blocks(Cu.Parts.cuts(ps, u, Cu.End.value{})) : Bls()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      +p = {Nt.Part{h, Sited(h, Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))} : Nt.Part}
      +v = Nat.add(List.length(&2, Cu.Cut, cs), u)
      +more = Ma.Parts.role(~limits, rest, v, Ma.Role{b, n, ns})
      +ds = Cu.Parts.cuts(rest, v, Cu.End.value{})
      +xs = Cu.Cuts.blocks(cs)
      %Equal.sym(Bls(), Cu.Cuts.blocks(List.append(&2, Cu.Cut, cs, ds)), List.append(&2, Fl.Block, xs, Cu.Cuts.blocks(ds)), blocks.app(cs, ds)) : {Bs(Ma.Homes.con(p, cs, more)) == _ : Bls()}
      %blocks.eq(~limits, rest, v, b, n, ns) : {Bs(Ma.Homes.con(p, cs, more)) == List.append(&2, Fl.Block, xs, _) : Bls()}
      con.bs(p, cs, more)

# what the main has for homes
def Homes(~limits: Cfg.Limits, +ps: Pts(), +b: Nat, +n: Nat, +ns: Nm.Names, +f: Nt.Fun) -> Parts():
  Cu.Homes.role(Sites(~limits, ps, 0n, b, n, ns), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), f)

def homes.eq(~limits: Cfg.Limits, +ps: Pts(), +b: Nat, +n: Nat, +ns: Nm.Names, +f: Nt.Fun) -> {Ma.Homes.parts(Ma.Parts.role(~limits, ps, 0n, Ma.Role{b, n, ns}), f) == Homes(~limits, ps, b, n, ns, f) : Parts()}:
  +h = Ma.Parts.role(~limits, ps, 0n, Ma.Role{b, n, ns})
  %sites.eq(~limits, ps, 0n, b, n, ns) : {Ma.Homes.parts(h, f) == Cu.Homes.role(_, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), f) : Parts()}
  %blocks.eq(~limits, ps, 0n, b, n, ns) : {Ma.Homes.parts(h, f) == Cu.Homes.role(Hs(h), _, f) : Parts()}
  parts.eq(~limits, h, f)

# They are valid
# --------------

def grown(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> G.Grown(Cu.Parts.funs(~limits, ps), Sites(~limits, ps, u, b, n, ns)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      (({==}, Sd.ext(Sl.Home.funs(~limits, bs), h, b, n, Ma.Cuts.waits(cs, ns))), grown(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), b, n, ns))

# gs has the functions of these homes
def Has(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names, +gs: List<&2, Nt.Fun>) -> Data:
  S.Sub(Nt.Parts.funs(Sites(~limits, ps, u, b, n, ns)), gs)

def has.fst(ps: Parts(), +qs: Parts(), +gs: List<&2, Nt.Fun>, h: S.Sub(Nt.Parts.funs(R.More.parts(ps, qs)), gs)) -> S.Sub(Nt.Parts.funs(ps), gs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, +fs}, +rest}:
      +more = Nt.Parts.funs(R.More.parts(rest, qs))
      +k = {h : S.Sub(R.Cat(fs, more), gs)}
      G.sub.app(fs, Nt.Parts.funs(rest), gs, Sd.sub.l(fs, more, gs, k), has.fst(rest, qs, gs, Sd.sub.r(fs, more, gs, k)))

def has(~limits: Cfg.Limits, +ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names, +bs: Bls(), +f: Nt.Fun, +gs: List<&2, Nt.Fun>, h: S.Sub(Nt.Parts.funs(Cu.Homes.role(Sites(~limits, ps, u, b, n, ns), bs, f)), gs)) -> Has(~limits, ps, u, b, n, ns, gs):
  has.fst(Sites(~limits, ps, u, b, n, ns), [Nt.Part{Cu.Home.cuts(), Sl.Blocks.sel(bs)}, Nt.Part{Cu.Home.hook(), [f]}], gs, h)

def each(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +zs: List<&2, Nat>, +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, n, gs),
  i: Has(~limits, ps, u, b, n, ns, gs), h: R.Each(Cu.Parts.funs(~limits, ps), fs, ds)) -> R.Each(Sites(~limits, ps, u, b, n, ns), gs, R.Join(ds, zs)):
  match ps i h:
    case Nil{} _ _:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest} +i Tuple{a, more}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      +ws = Ma.Cuts.waits(cs, ns)
      +xs = Sl.Home.funs(~limits, bs)
      +v = Nat.add(List.length(&2, Cu.Cut, cs), u)
      +as = Sited(h, xs, b, n, ws)
      +qs = Nt.Parts.funs(Sites(~limits, rest, v, b, n, ns))
      (Sd.are(xs, h, R.Len(xs), b, n, ws, fs, gs, ds, zs, s, off, a, Sd.sub.l(as, qs, gs, i)), each(~limits, rest, v, b, n, ns, fs, gs, ds, zs, s, off, Sd.sub.r(as, qs, gs, i), more))
