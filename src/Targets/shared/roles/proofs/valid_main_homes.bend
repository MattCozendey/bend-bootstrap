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

def parts.eq(~limits: Cfg.Limits, h: Ma.Homes, +f: Nt.Fun) -> {Ma.Homes.parts(~limits, h, f) == Cu.Homes.role(~limits, Hs(h), Bs(h), f) : Parts()}:
  match h:
    case Ma.Homes{+hs, +bs}:
      {==}

# the homes with their sites. u: the number of the first cut
def Sites(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> Parts():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{+h, +bs}, rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      Con{Nt.Part{h, Ma.Funs.site(Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))}, Sites(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), b, n, ns)}

def sites.eq(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> {Hs(Ma.Parts.role(~limits, ps, u, Ma.Role{b, n, ns})) == Sites(~limits, ps, u, b, n, ns) : Parts()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      +p = {Nt.Part{h, Ma.Funs.site(Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))} : Nt.Part}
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
      +p = {Nt.Part{h, Ma.Funs.site(Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns))} : Nt.Part}
      +v = Nat.add(List.length(&2, Cu.Cut, cs), u)
      +more = Ma.Parts.role(~limits, rest, v, Ma.Role{b, n, ns})
      +ds = Cu.Parts.cuts(rest, v, Cu.End.value{})
      +xs = Cu.Cuts.blocks(cs)
      %Equal.sym(Bls(), Cu.Cuts.blocks(List.append(&2, Cu.Cut, cs, ds)), List.append(&2, Fl.Block, xs, Cu.Cuts.blocks(ds)), blocks.app(cs, ds)) : {Bs(Ma.Homes.con(p, cs, more)) == _ : Bls()}
      %blocks.eq(~limits, rest, v, b, n, ns) : {Bs(Ma.Homes.con(p, cs, more)) == List.append(&2, Fl.Block, xs, _) : Bls()}
      con.bs(p, cs, more)

# what the main has for homes
def Homes(~limits: Cfg.Limits, +ps: Pts(), +b: Nat, +n: Nat, +ns: Nm.Names, +f: Nt.Fun) -> Parts():
  Cu.Homes.role(~limits, Sites(~limits, ps, 0n, b, n, ns), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), f)

def homes.eq(~limits: Cfg.Limits, +ps: Pts(), +b: Nat, +n: Nat, +ns: Nm.Names, +f: Nt.Fun) -> {Ma.Homes.parts(~limits, Ma.Parts.role(~limits, ps, 0n, Ma.Role{b, n, ns}), f) == Homes(~limits, ps, b, n, ns, f) : Parts()}:
  +h = Ma.Parts.role(~limits, ps, 0n, Ma.Role{b, n, ns})
  %sites.eq(~limits, ps, 0n, b, n, ns) : {Ma.Homes.parts(~limits, h, f) == Cu.Homes.role(~limits, _, Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), f) : Parts()}
  %blocks.eq(~limits, ps, 0n, b, n, ns) : {Ma.Homes.parts(~limits, h, f) == Cu.Homes.role(~limits, Hs(h), _, f) : Parts()}
  parts.eq(~limits, h, f)

# They are valid
# --------------

def ext.site(fs: List<&2, Nt.Fun>, +b: Nat, +n: Nat, +ws: List<&2, Ma.Waiter>, +h: Nt.Home, +u: Nat) -> G.Ext(fs, Ma.Funs.site(fs, b, n, ws), h, u):
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +m, +c}, +rest}:
      (({==}, {==}), ext.site(rest, b, n, ws, h, 1n+u))

def grown(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names) -> G.Grown(Cu.Parts.funs(~limits, ps), Sites(~limits, ps, u, b, n, ns)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      (({==}, ext.site(Sl.Home.funs(~limits, bs), b, n, Ma.Cuts.waits(cs, ns), h, 0n)), grown(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), b, n, ns))

def site.ends(xs: List<&2, Nt.Fun>, +b: Nat, +n: Nat, +ws: List<&2, Ma.Waiter>) -> {Si.ends(xs) == Si.ends(Ma.Funs.site(xs, b, n, ws)) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, r => Con{14n, r}, Si.ends(rest), Si.ends(Ma.Funs.site(rest, b, n, ws)), site.ends(rest, b, n, ws))

def sites.are(+xs: List<&2, Nt.Fun>, +b: Nat, +n: Nat, +ws: List<&2, Ma.Waiter>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +zs: List<&2, Nat>, +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, n, gs),
  h: N.Are(xs, Si.ends(xs), fs, ds)) -> N.Are(Ma.Funs.site(xs, b, n, ws), Si.ends(Ma.Funs.site(xs, b, n, ws)), gs, R.Join(ds, zs)):
  %site.ends(xs, b, n, ws) : N.Are(Ma.Funs.site(xs, b, n, ws), _, gs, R.Join(ds, zs))
  Si.sites.ok(xs, b, n, ws, fs, gs, ds, zs, s, off, h)

def each(~limits: Cfg.Limits, ps: Pts(), +u: Nat, +b: Nat, +n: Nat, +ns: Nm.Names, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +zs: List<&2, Nat>, +s: S.Sub(fs, gs), +off: Si.Offers(Ma.Args.most(), b, n, gs),
  h: R.Each(Cu.Parts.funs(~limits, ps), fs, ds)) -> R.Each(Sites(~limits, ps, u, b, n, ns), gs, R.Join(ds, zs)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{a, more}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      +ws = Ma.Cuts.waits(cs, ns)
      +xs = Sl.Home.funs(~limits, bs)
      (sites.are(xs, b, n, ws, fs, gs, ds, zs, s, off, a), each(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), b, n, ns, fs, gs, ds, zs, s, off, more))
