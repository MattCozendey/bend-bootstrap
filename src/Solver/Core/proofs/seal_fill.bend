import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ./part_cut.bend as Pc
import ./seal_book.bend as Sb
import ./sealed.bend as Se
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_book.bend as Pb
import ./ctx.bend as Ctx

# A part of the sealed book is the sealed part
# ==========================================

def Defs() -> Data:
  Ctx.Defs()

def two_defs(b: Bool, -d: Bk.Def, -f: Bk.Def, -x: Defs(), -y: Defs(), e: {x == y : Defs()}) -> {Con{Sb.Def.sealed(Pf.put(b, d, f)), x} == Con{Pf.put(b, Sb.Def.sealed(d), Sb.Def.sealed(f)), y} : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(d), r}, x, y, e)
    case False{}:
      Equal.cong(Defs(), Defs(), r => Con{Sb.Def.sealed(f), r}, x, y, e)

def seal_con(d: Bk.Def, -r: Defs()) -> {Se.Sealed(Con{d, r}) == Con{Sb.Def.sealed(d), Se.Sealed(r)} : Defs()}:
  match d:
    case Bk.Def{k, T, v, o}:
      {==}

def fill_con(o: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Pc.Ks(), +f: Bk.Def) -> {Pf.fill(Con{Se.Sealed.def(o, k, T, v), rest}, ks, f) == Con{Pf.put(Th.Names.has(ks, k), Se.Sealed.def(o, k, T, v), f), Pf.fill(rest, ks, f)} : Defs()}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def seal_fill(ds: Defs(), +ks: Pc.Ks(), +f: Bk.Def) -> {Se.Sealed(Pf.fill(ds, ks, f)) == Pf.fill(Se.Sealed(ds), ks, Sb.Def.sealed(f)) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +b = Th.Names.has(ks, k)
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      %Equal.sym(Defs(), Se.Sealed(Con{Pf.put(b, d, f), Pf.fill(rest, ks, f)}), Con{Sb.Def.sealed(Pf.put(b, d, f)), Se.Sealed(Pf.fill(rest, ks, f))}, seal_con(Pf.put(b, d, f), Pf.fill(rest, ks, f))) : {_ == Pf.fill(Se.Sealed(Con{Bk.Def{k, T, v, o}, rest}), ks, Sb.Def.sealed(f)) : Defs()}
      %Equal.sym(Defs(), Pf.fill(Con{Se.Sealed.def(o, k, T, v), Se.Sealed(rest)}, ks, Sb.Def.sealed(f)), Con{Pf.put(b, Se.Sealed.def(o, k, T, v), Sb.Def.sealed(f)), Pf.fill(Se.Sealed(rest), ks, Sb.Def.sealed(f))}, fill_con(o, k, T, v, Se.Sealed(rest), ks, Sb.Def.sealed(f))) :
          {Con{Sb.Def.sealed(Pf.put(b, d, f)), Se.Sealed(Pf.fill(rest, ks, f))} == _ : Defs()}
      two_defs(b, d, f, Se.Sealed(Pf.fill(rest, ks, f)), Pf.fill(Se.Sealed(rest), ks, Sb.Def.sealed(f)), seal_fill(rest, ks, f))

def filled_con(o: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Pc.Ks()) ->
  {Pf.filled(Con{Se.Sealed.def(o, k, T, v), rest}, ks) == Pf.filled.if(Th.Names.has(ks, k), Con{Se.Sealed.def(o, k, T, v), Pf.fill(rest, ks, Se.Sealed.def(o, k, T, v))}, Pf.filled(rest, ks)) : Defs()}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def filled_if(b: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +ks: Pc.Ks(), ih: {Se.Sealed(Pf.filled(rest, ks)) == Pf.filled(Se.Sealed(rest), ks) : Defs()}) ->
  {Se.Sealed(Pf.filled.if(b, Con{Bk.Def{k, T, v, o}, Pf.fill(rest, ks, Bk.Def{k, T, v, o})}, Pf.filled(rest, ks))) == Pf.filled.if(b, Con{Se.Sealed.def(o, k, T, v), Pf.fill(Se.Sealed(rest), ks, Se.Sealed.def(o, k, T, v))}, Pf.filled(Se.Sealed(rest), ks)) : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), r => Con{Se.Sealed.def(o, k, T, v), r}, Se.Sealed(Pf.fill(rest, ks, Bk.Def{k, T, v, o})), Pf.fill(Se.Sealed(rest), ks, Se.Sealed.def(o, k, T, v)), seal_fill(rest, ks, Bk.Def{k, T, v, o}))
    case False{}:
      ih

def seal_filled(ds: Defs(), +ks: Pc.Ks()) -> {Se.Sealed(Pf.filled(ds, ks)) == Pf.filled(Se.Sealed(ds), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), Pf.filled(Con{Se.Sealed.def(o, k, T, v), Se.Sealed(rest)}, ks), Pf.filled.if(Th.Names.has(ks, k), Con{Se.Sealed.def(o, k, T, v), Pf.fill(Se.Sealed(rest), ks, Se.Sealed.def(o, k, T, v))}, Pf.filled(Se.Sealed(rest), ks)), filled_con(o, k, T, v, Se.Sealed(rest), ks)) :
          {Se.Sealed(Pf.filled(Con{Bk.Def{k, T, v, o}, rest}, ks)) == _ : Defs()}
      filled_if(Th.Names.has(ks, k), k, T, v, o, rest, ks, seal_filled(rest, ks))
