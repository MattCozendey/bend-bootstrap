import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ./part_cut.bend as Pc
import ./seal_book.bend as Sb
import ./sealed.bend as Se
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/split.bend as By

# A part of the sealed book is the sealed part
# ==========================================

def Defs() -> Data:
  List<&2, Bk.Def>

def two_defs(b: Bool, -d: Bk.Def, -f: Bk.Def, -x: Defs(), -y: Defs(), e: {x == y : Defs()}) -> {Con{Sb.Def.sealed(Pf.put(b, d, f)), x} == Con{Pf.put(b, Sb.Def.sealed(d), Sb.Def.sealed(f)), y} : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(d), r}, x, y, e)
    case False{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(f), r}, x, y, e)

def seal_con(d: Bk.Def, -r: Defs()) -> {Se.Sealed(Con{d, r}) == Con{Sb.Def.sealed(d), Se.Sealed(r)} : Defs()}:
  match d:
    case Bk.Def{_, T, _, _}:
      {==}

def seal_fill(ds: Defs(), +ks: Pc.Ks(), +f: Bk.Def) -> {Se.Sealed(Pf.fill(ds, ks, f)) == Pf.fill(Se.Sealed(ds), ks, Sb.Def.sealed(f)) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t2 = Pf.fill(rest, ks, f)
      -t1 = Sb.Def.sealed(f)
      -t3 = Pf.fill(Se.Sealed(rest), ks, t1)
      +b = Th.Names.has(ks, k)
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      +t4 = Pf.put(b, d, f)
      %Equal.sym(Defs(), Se.Sealed(Con{t4, t2}), Con{Sb.Def.sealed(t4), Se.Sealed(t2)}, seal_con(t4, t2)) : {_ == Pf.fill(Se.Sealed(ds), ks, t1) : Defs()}
      %Equal.sym(Defs(), Pf.fill(Con{Se.Sealed.def(o, k, T, v), Se.Sealed(rest)}, ks, t1), Con{Pf.put(b, Se.Sealed.def(o, k, T, v), t1), t3}, By.bool(o, o2 => {Pf.fill(Con{Se.Sealed.def(o2, k, T, v), Se.Sealed(rest)}, ks, t1) == Con{Pf.put(Th.Names.has(ks, k), Se.Sealed.def(o2, k, T, v), t1), t3} : Defs()}, {==}, {==})) :
          {Con{Sb.Def.sealed(t4), Se.Sealed(t2)} == _ : Defs()}
      two_defs(b, d, f, Se.Sealed(t2), t3, seal_fill(rest, ks, f))

def seal_filled(ds: Defs(), +ks: Pc.Ks()) -> {Se.Sealed(Pf.filled(ds, ks)) == Pf.filled(Se.Sealed(ds), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t2 = Se.Sealed(rest)
      -t1 = Se.Sealed.def(o, k, T, v)
      %Equal.sym(Defs(), Pf.filled(Con{t1, t2}, ks), Pf.filled.if(Th.Names.has(ks, k), Con{t1, Pf.fill(t2, ks, t1)}, Pf.filled(t2, ks)), By.bool(o, o2 => (-t3 = Se.Sealed.def(o2, k, T, v); {Pf.filled(Con{t3, t2}, ks) == Pf.filled.if(Th.Names.has(ks, k), Con{t3, Pf.fill(t2, ks, t3)}, Pf.filled(t2, ks)) : Defs()}), {==}, {==})) :
          {Se.Sealed(Pf.filled(ds, ks)) == _ : Defs()}
      By.bool(Th.Names.has(ks, k), b => {Se.Sealed(Pf.filled.if(b, Con{Bk.Def{k, T, v, o}, Pf.fill(rest, ks, Bk.Def{k, T, v, o})}, Pf.filled(rest, ks))) == Pf.filled.if(b, Con{t1, Pf.fill(t2, ks, t1)}, Pf.filled(t2, ks)) : Defs()}, (%seal_fill(rest, ks, Bk.Def{k, T, v, o}) : {Con{t1, Se.Sealed(Pf.fill(rest, ks, Bk.Def{k, T, v, o}))} == Con{t1, _} : Defs()}; {==}), seal_filled(rest, ks))
