# Naive: the bytes of a value
# ===========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ../../../Program/impl.bend as Pg
import ../spec.bend as Sp

# The terms that Term.of gives
# ----------------------------

def nf(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lab{k}:
      Bk.Term.Lab{k}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, nf(a), nf(b)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case _:
      Bk.Term.Efq{}

def ty.nf(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {Bk.Term.Efq{} == nf(t) : Bk.Term}:
  match t:
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Var{z0}) : Bk.Term}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Ref{z0}) : Bk.Term}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Ann{z0, z1}) : Bk.Term}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Let{z0, z1, z2}) : Bk.Term}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Min{z0, z1}) : Bk.Term}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Lam{z0, z1}) : Bk.Term}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.App{z0, z1, z2}) : Bk.Term}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Tup{z0, z1, z2}) : Bk.Term}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Prj{z0}) : Bk.Term}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Lab{z0}) : Bk.Term}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Mat{z0, z1, z2}) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Efq{}) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Rfl{}) : Bk.Term}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(Bk.Term.Rwt{z0, z1, z2}) : Bk.Term}, h)

def node.nf(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}:
  match t:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Var{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Ref{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Typ{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.App{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Enu{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Lab{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Rfl{}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)) : Bk.Term}, h)

def runs.nf(t: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.runs(t) == True{} : Bool}) -> {Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}:
  match t:
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Var{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Typ{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Lam{z0, z1}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Prj{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Enu{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Lab{z0}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Efq{}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ff({Bk.Term.Efq{} == nf(El.Term.subst(Bk.Term.Rfl{}, e, 0n)) : Bk.Term}, h)

def rt.nf(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {Bk.Term.Efq{} == nf(Gh.rt(xs, k)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def of.val(g: Gh.G, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {Sp.Term.of(Gh.val(sg, g)) == nf(Gh.tm(g)) : Bk.Term}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{+t}:
      ty.nf(t, h)
    case Gh.G.tup{+q, +a, +b}:
      (ha, hb) = h
      %of.val(a, sg, ds, ha) : {Bk.Term.Tup{q, Sp.Term.of(Gh.val(sg, a)), Sp.Term.of(Gh.val(sg, b))} == Bk.Term.Tup{q, _, nf(Gh.tm(b))} : Bk.Term}
      %of.val(b, sg, ds, hb) : {Bk.Term.Tup{q, Sp.Term.of(Gh.val(sg, a)), Sp.Term.of(Gh.val(sg, b))} == Bk.Term.Tup{q, Sp.Term.of(Gh.val(sg, a)), _} : Bk.Term}
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{+u, +es}:
      (ht, _) = h
      node.nf(u, Gh.te(es), ht)
    case Gh.G.par{+k, _, +xs, _, _}:
      rt.nf(Gh.xa(xs), k)
    case Gh.G.thk{+u, +es}:
      (hr, _) = h
      runs.nf(u, Gh.te(es), hr)
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}

# Bytes
# -----

def word0(+t: Bk.Term) -> {Pg.Program.unword(0n, nf(t)) == Pg.Program.unword(0n, t) : Maybe<&2, Word(0n)>}:
  match t:
    case Bk.Term.Tup{q, a, b}:
      match q:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Lab{_}:
              match b:
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Tup{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def word.s(+p: Nat, +t: Bk.Term, ih: @+w: Bk.Term -> {Pg.Program.unword(p, nf(w)) == Pg.Program.unword(p, w) : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, nf(t)) == Pg.Program.unword(1n+p, t) : Maybe<&2, Word(1n+p)>}:
  match t:
    case Bk.Term.Tup{q1, a1, b1}:
      match q1:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a1:
            case Bk.Term.Lab{+k}:
              match b1:
                case Bk.Term.Tup{q2, a2, b2}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q2{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match a2:
                        case Bk.Term.Tup{q3, a3, b3}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q2{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match a3:
                                case Bk.Term.Lab{+bt}:
                                  match b3:
                                    case Bk.Term.Lab{+u1}:
                                      match b2:
                                        case Bk.Term.Tup{q4, +w, b4}:
                                          match q4:
                                            case Bk.Quan.Q0{}:
                                              {==}
                                            case Bk.Quan.Q2{}:
                                              {==}
                                            case Bk.Quan.Q1{}:
                                              match b4:
                                                case Bk.Term.Lab{+u2}:
                                                  Equal.cong(Maybe<&2, Word(p)>, Maybe<&2, Word(1n+p)>, z => Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(bt), z), Pg.Program.unword(p, nf(w)), Pg.Program.unword(p, w), ih(w))
                                                case Bk.Term.Var{_}:
                                                  {==}
                                                case Bk.Term.Ref{_}:
                                                  {==}
                                                case Bk.Term.Ann{_, _}:
                                                  {==}
                                                case Bk.Term.Let{_, _, _}:
                                                  {==}
                                                case Bk.Term.Typ{_}:
                                                  {==}
                                                case Bk.Term.Min{_, _}:
                                                  {==}
                                                case Bk.Term.All{_, _, _}:
                                                  {==}
                                                case Bk.Term.Lam{_, _}:
                                                  {==}
                                                case Bk.Term.App{_, _, _}:
                                                  {==}
                                                case Bk.Term.Sig{_, _, _}:
                                                  {==}
                                                case Bk.Term.Tup{_, _, _}:
                                                  {==}
                                                case Bk.Term.Prj{_}:
                                                  {==}
                                                case Bk.Term.Enu{_}:
                                                  {==}
                                                case Bk.Term.Mat{_, _, _}:
                                                  {==}
                                                case Bk.Term.Efq{}:
                                                  {==}
                                                case Bk.Term.Eql{_, _, _}:
                                                  {==}
                                                case Bk.Term.Rfl{}:
                                                  {==}
                                                case Bk.Term.Rwt{_, _, _}:
                                                  {==}
                                        case Bk.Term.Var{_}:
                                          {==}
                                        case Bk.Term.Ref{_}:
                                          {==}
                                        case Bk.Term.Ann{_, _}:
                                          {==}
                                        case Bk.Term.Let{_, _, _}:
                                          {==}
                                        case Bk.Term.Typ{_}:
                                          {==}
                                        case Bk.Term.Min{_, _}:
                                          {==}
                                        case Bk.Term.All{_, _, _}:
                                          {==}
                                        case Bk.Term.Lam{_, _}:
                                          {==}
                                        case Bk.Term.App{_, _, _}:
                                          {==}
                                        case Bk.Term.Sig{_, _, _}:
                                          {==}
                                        case Bk.Term.Prj{_}:
                                          {==}
                                        case Bk.Term.Enu{_}:
                                          {==}
                                        case Bk.Term.Lab{_}:
                                          {==}
                                        case Bk.Term.Mat{_, _, _}:
                                          {==}
                                        case Bk.Term.Efq{}:
                                          {==}
                                        case Bk.Term.Eql{_, _, _}:
                                          {==}
                                        case Bk.Term.Rfl{}:
                                          {==}
                                        case Bk.Term.Rwt{_, _, _}:
                                          {==}
                                    case Bk.Term.Var{_}:
                                      {==}
                                    case Bk.Term.Ref{_}:
                                      {==}
                                    case Bk.Term.Ann{_, _}:
                                      {==}
                                    case Bk.Term.Let{_, _, _}:
                                      {==}
                                    case Bk.Term.Typ{_}:
                                      {==}
                                    case Bk.Term.Min{_, _}:
                                      {==}
                                    case Bk.Term.All{_, _, _}:
                                      {==}
                                    case Bk.Term.Lam{_, _}:
                                      {==}
                                    case Bk.Term.App{_, _, _}:
                                      {==}
                                    case Bk.Term.Sig{_, _, _}:
                                      {==}
                                    case Bk.Term.Tup{_, _, _}:
                                      {==}
                                    case Bk.Term.Prj{_}:
                                      {==}
                                    case Bk.Term.Enu{_}:
                                      {==}
                                    case Bk.Term.Mat{_, _, _}:
                                      {==}
                                    case Bk.Term.Efq{}:
                                      {==}
                                    case Bk.Term.Eql{_, _, _}:
                                      {==}
                                    case Bk.Term.Rfl{}:
                                      {==}
                                    case Bk.Term.Rwt{_, _, _}:
                                      {==}
                                case Bk.Term.Var{_}:
                                  {==}
                                case Bk.Term.Ref{_}:
                                  {==}
                                case Bk.Term.Ann{_, _}:
                                  {==}
                                case Bk.Term.Let{_, _, _}:
                                  {==}
                                case Bk.Term.Typ{_}:
                                  {==}
                                case Bk.Term.Min{_, _}:
                                  {==}
                                case Bk.Term.All{_, _, _}:
                                  {==}
                                case Bk.Term.Lam{_, _}:
                                  {==}
                                case Bk.Term.App{_, _, _}:
                                  {==}
                                case Bk.Term.Sig{_, _, _}:
                                  {==}
                                case Bk.Term.Tup{_, _, _}:
                                  {==}
                                case Bk.Term.Prj{_}:
                                  {==}
                                case Bk.Term.Enu{_}:
                                  {==}
                                case Bk.Term.Mat{_, _, _}:
                                  {==}
                                case Bk.Term.Efq{}:
                                  {==}
                                case Bk.Term.Eql{_, _, _}:
                                  {==}
                                case Bk.Term.Rfl{}:
                                  {==}
                                case Bk.Term.Rwt{_, _, _}:
                                  {==}
                        case Bk.Term.Var{_}:
                          {==}
                        case Bk.Term.Ref{_}:
                          {==}
                        case Bk.Term.Ann{_, _}:
                          {==}
                        case Bk.Term.Let{_, _, _}:
                          {==}
                        case Bk.Term.Typ{_}:
                          {==}
                        case Bk.Term.Min{_, _}:
                          {==}
                        case Bk.Term.All{_, _, _}:
                          {==}
                        case Bk.Term.Lam{_, _}:
                          {==}
                        case Bk.Term.App{_, _, _}:
                          {==}
                        case Bk.Term.Sig{_, _, _}:
                          {==}
                        case Bk.Term.Prj{_}:
                          {==}
                        case Bk.Term.Enu{_}:
                          {==}
                        case Bk.Term.Lab{_}:
                          {==}
                        case Bk.Term.Mat{_, _, _}:
                          {==}
                        case Bk.Term.Efq{}:
                          {==}
                        case Bk.Term.Eql{_, _, _}:
                          {==}
                        case Bk.Term.Rfl{}:
                          {==}
                        case Bk.Term.Rwt{_, _, _}:
                          {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def word(n: Nat, +t: Bk.Term) -> {Pg.Program.unword(n, nf(t)) == Pg.Program.unword(n, t) : Maybe<&2, Word(n)>}:
  match n:
    case 0n:
      word0(t)
    case 1n++p:
      word.s(p, t, w => word(p, w))

def bytes(t: Bk.Term) -> {Pg.Program.unbytes(nf(t)) == Pg.Program.unbytes(t) : Maybe<&2, List<&2, Word(8n)>>}:
  match t:
    case Bk.Term.Tup{q1, a1, b1}:
      match q1:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a1:
            case Bk.Term.Lab{+k}:
              match b1:
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Tup{q2, +w, b2}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q2{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match b2:
                        case Bk.Term.Tup{q3, +r, b3}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q2{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match b3:
                                case Bk.Term.Lab{+u}:
                                  %word(8n, w) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, nf(w)), Pg.Program.unbytes(nf(r))) == Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), _, Pg.Program.unbytes(r)) : Maybe<&2, List<&2, Word(8n)>>}
                                  %bytes(r) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, nf(w)), Pg.Program.unbytes(nf(r))) == Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, nf(w)), _) : Maybe<&2, List<&2, Word(8n)>>}
                                  {==}
                                case Bk.Term.Var{_}:
                                  {==}
                                case Bk.Term.Ref{_}:
                                  {==}
                                case Bk.Term.Ann{_, _}:
                                  {==}
                                case Bk.Term.Let{_, _, _}:
                                  {==}
                                case Bk.Term.Typ{_}:
                                  {==}
                                case Bk.Term.Min{_, _}:
                                  {==}
                                case Bk.Term.All{_, _, _}:
                                  {==}
                                case Bk.Term.Lam{_, _}:
                                  {==}
                                case Bk.Term.App{_, _, _}:
                                  {==}
                                case Bk.Term.Sig{_, _, _}:
                                  {==}
                                case Bk.Term.Tup{_, _, _}:
                                  {==}
                                case Bk.Term.Prj{_}:
                                  {==}
                                case Bk.Term.Enu{_}:
                                  {==}
                                case Bk.Term.Mat{_, _, _}:
                                  {==}
                                case Bk.Term.Efq{}:
                                  {==}
                                case Bk.Term.Eql{_, _, _}:
                                  {==}
                                case Bk.Term.Rfl{}:
                                  {==}
                                case Bk.Term.Rwt{_, _, _}:
                                  {==}
                        case Bk.Term.Var{_}:
                          {==}
                        case Bk.Term.Ref{_}:
                          {==}
                        case Bk.Term.Ann{_, _}:
                          {==}
                        case Bk.Term.Let{_, _, _}:
                          {==}
                        case Bk.Term.Typ{_}:
                          {==}
                        case Bk.Term.Min{_, _}:
                          {==}
                        case Bk.Term.All{_, _, _}:
                          {==}
                        case Bk.Term.Lam{_, _}:
                          {==}
                        case Bk.Term.App{_, _, _}:
                          {==}
                        case Bk.Term.Sig{_, _, _}:
                          {==}
                        case Bk.Term.Prj{_}:
                          {==}
                        case Bk.Term.Enu{_}:
                          {==}
                        case Bk.Term.Lab{_}:
                          {==}
                        case Bk.Term.Mat{_, _, _}:
                          {==}
                        case Bk.Term.Efq{}:
                          {==}
                        case Bk.Term.Eql{_, _, _}:
                          {==}
                        case Bk.Term.Rfl{}:
                          {==}
                        case Bk.Term.Rwt{_, _, _}:
                          {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# the bytes of the value g are those of its term
def val.bytes(+g: Gh.G, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> {Sp.Val.bytes(Gh.val(sg, g)) == Pg.Program.unbytes(Gh.tm(g)) : Maybe<&2, List<&2, Word(8n)>>}:
  %bytes(Gh.tm(g)) : {Pg.Program.unbytes(Sp.Term.of(Gh.val(sg, g))) == _ : Maybe<&2, List<&2, Word(8n)>>}
  %of.val(g, sg, ds, h) : {Pg.Program.unbytes(Sp.Term.of(Gh.val(sg, g))) == Pg.Program.unbytes(_) : Maybe<&2, List<&2, Word(8n)>>}
  {==}

# Data
# ----

# t is made of pairs, labels and Rfl
def isd(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Tup{_, a, b}:
      isd(a) && isd(b)
    case _:
      False{}

def gd(t: Bk.Term) -> Gh.G:
  match t:
    case Bk.Term.Lab{k}:
      Gh.G.lab{k}
    case Bk.Term.Tup{q, a, b}:
      Gh.G.tup{q, gd(a), gd(b)}
    case _:
      Gh.G.rfl{}

type GD<-t: Bk.Term, -sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>> is Data:
  GD.mk{ht: {Gh.tm(gd(t)) == t : Bk.Term}, hv: {Gh.val(sg, gd(t)) == Sp.Val.of(t) : Cd.Val}, hf: {Gh.full(gd(t)) == True{} : Bool}, hw: Gh.wf(gd(t), ds)}

def or.t(d: Bool, b: Bool, c: Bool, h: {b == True{} : Bool}, g: {c == True{} : Bool}) -> {Bool.and(Bool.or(d, b), c) == True{} : Bool}:
  match d b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      K.ff({False{} == True{} : Bool}, g)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      K.ff({False{} == True{} : Bool}, g)
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      K.ff({False{} == True{} : Bool}, g)
    case False{} False{} True{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} False{} False{}:
      K.ff({False{} == True{} : Bool}, h)

def gd.tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, x: GD<a, sg, ds>, y: GD<b, sg, ds>) -> GD<Bk.Term.Tup{q, a, b}, sg, ds>:
  match x y:
    case GD.mk{t1, v1, f1, w1} GD.mk{t2, v2, f2, w2}:
      GD.mk{(%Equal.sym(Bk.Term, Gh.tm(gd(a)), a, t1) : {Bk.Term.Tup{q, _, Gh.tm(gd(b))} == Bk.Term.Tup{q, a, b} : Bk.Term}; (%Equal.sym(Bk.Term, Gh.tm(gd(b)), b, t2) : {Bk.Term.Tup{q, a, _} == Bk.Term.Tup{q, a, b} : Bk.Term}; {==} : {Bk.Term.Tup{q, a, Gh.tm(gd(b))} == Bk.Term.Tup{q, a, b} : Bk.Term}) : {Gh.tm(gd(Bk.Term.Tup{q, a, b})) == Bk.Term.Tup{q, a, b} : Bk.Term}),
        (%v1 : {Cd.Val.tup{q, Gh.val(sg, gd(a)), Gh.val(sg, gd(b))} == Cd.Val.tup{q, _, Sp.Val.of(b)} : Cd.Val}; (%v2 : {Cd.Val.tup{q, Gh.val(sg, gd(a)), Gh.val(sg, gd(b))} == Cd.Val.tup{q, Gh.val(sg, gd(a)), _} : Cd.Val}; {==} : {Cd.Val.tup{q, Gh.val(sg, gd(a)), Gh.val(sg, gd(b))} == Cd.Val.tup{q, Gh.val(sg, gd(a)), Sp.Val.of(b)} : Cd.Val}) : {Gh.val(sg, gd(Bk.Term.Tup{q, a, b})) == Sp.Val.of(Bk.Term.Tup{q, a, b}) : Cd.Val}),
        or.t(Cd.Quan.is_dead(q), Gh.full(gd(a)), Gh.full(gd(b)), f1, f2), (w1, w2)}

def gd.ok(t: Bk.Term, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, +h: {isd(t) == True{} : Bool}) -> GD<t, sg, ds>:
  match t:
    case Bk.Term.Lab{_}:
      GD.mk{{==}, {==}, {==}, {==}}
    case Bk.Term.Rfl{}:
      GD.mk{{==}, {==}, {==}, {==}}
    case Bk.Term.Tup{+q, +a, +b}:
      gd.tup(q, a, b, sg, ds, gd.ok(a, sg, ds, K.and.l(isd(a), isd(b), h)), gd.ok(b, sg, ds, K.and.r(isd(a), isd(b), h)))
    case Bk.Term.Var{+z0}:
      K.ff(GD<Bk.Term.Var{z0}, sg, ds>, h)
    case Bk.Term.Ref{+z0}:
      K.ff(GD<Bk.Term.Ref{z0}, sg, ds>, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(GD<Bk.Term.Ann{z0, z1}, sg, ds>, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.Let{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Typ{+z0}:
      K.ff(GD<Bk.Term.Typ{z0}, sg, ds>, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(GD<Bk.Term.Min{z0, z1}, sg, ds>, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.All{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(GD<Bk.Term.Lam{z0, z1}, sg, ds>, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.App{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.Sig{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Prj{+z0}:
      K.ff(GD<Bk.Term.Prj{z0}, sg, ds>, h)
    case Bk.Term.Enu{+z0}:
      K.ff(GD<Bk.Term.Enu{z0}, sg, ds>, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.Mat{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Efq{}:
      K.ff(GD<Bk.Term.Efq{}, sg, ds>, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.Eql{z0, z1, z2}, sg, ds>, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(GD<Bk.Term.Rwt{z0, z1, z2}, sg, ds>, h)

# a value whose term is data is the value of that term
def ty.isd(t: Bk.Term, h: {Gh.is_ty(t) == True{} : Bool}) -> {False{} == isd(t) : Bool}:
  match t:
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({False{} == isd(Bk.Term.Var{z0}) : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({False{} == isd(Bk.Term.Ref{z0}) : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({False{} == isd(Bk.Term.Ann{z0, z1}) : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({False{} == isd(Bk.Term.Let{z0, z1, z2}) : Bool}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({False{} == isd(Bk.Term.Min{z0, z1}) : Bool}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({False{} == isd(Bk.Term.Lam{z0, z1}) : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({False{} == isd(Bk.Term.App{z0, z1, z2}) : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({False{} == isd(Bk.Term.Tup{z0, z1, z2}) : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({False{} == isd(Bk.Term.Prj{z0}) : Bool}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({False{} == isd(Bk.Term.Lab{z0}) : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({False{} == isd(Bk.Term.Mat{z0, z1, z2}) : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({False{} == isd(Bk.Term.Efq{}) : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({False{} == isd(Bk.Term.Rfl{}) : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({False{} == isd(Bk.Term.Rwt{z0, z1, z2}) : Bool}, h)

def node.isd(t: Bk.Term, -e: List<&2, Bk.Term>, h: {El.Term.takes(t) == True{} : Bool}) -> {False{} == isd(El.Term.subst(t, e, 0n)) : Bool}:
  match t:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Var{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Ref{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)) : Bool}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Typ{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)) : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.App{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Enu{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Lab{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Rfl{}, e, 0n)) : Bool}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)) : Bool}, h)

def runs.isd(t: Bk.Term, -e: List<&2, Bk.Term>, h: {Gh.runs(t) == True{} : Bool}) -> {False{} == isd(El.Term.subst(t, e, 0n)) : Bool}:
  match t:
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
    case Bk.Term.Var{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Var{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Typ{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Lam{z0, z1}, e, 0n)) : Bool}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Prj{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Prj{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Enu{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Lab{+z0}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Lab{z0}, e, 0n)) : Bool}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Efq{}, e, 0n)) : Bool}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)) : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({False{} == isd(El.Term.subst(Bk.Term.Rfl{}, e, 0n)) : Bool}, h)

def rt.isd(xs: List<&2, El.Arg>, -k: List<&2, Word(8n)>) -> {False{} == isd(Gh.rt(xs, k)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, _}:
      {==}

def isd.no(-X: Type, -t: Bk.Term, e: {False{} == isd(t) : Bool}, d: {isd(t) == True{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, isd(t), True{}, e, d))

def val.data(g: Gh.G, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds), +d: {isd(Gh.tm(g)) == True{} : Bool}) -> {Gh.val(sg, g) == Sp.Val.of(Gh.tm(g)) : Cd.Val}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{+t}:
      isd.no({Cd.Val.opq{} == Sp.Val.of(t) : Cd.Val}, t, ty.isd(t, h), d)
    case Gh.G.tup{+q, +a, +b}:
      (ha, hb) = h
      %val.data(a, sg, ds, ha, K.and.l(isd(Gh.tm(a)), isd(Gh.tm(b)), d)) : {Cd.Val.tup{q, Gh.val(sg, a), Gh.val(sg, b)} == Cd.Val.tup{q, _, Sp.Val.of(Gh.tm(b))} : Cd.Val}
      %val.data(b, sg, ds, hb, K.and.r(isd(Gh.tm(a)), isd(Gh.tm(b)), d)) : {Cd.Val.tup{q, Gh.val(sg, a), Gh.val(sg, b)} == Cd.Val.tup{q, Gh.val(sg, a), _} : Cd.Val}
      {==}
    case Gh.G.bad{+i}:
      K.ff({Gh.val(sg, Gh.G.bad{i}) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.ref{+k, +v}:
      K.ff({Gh.val(sg, Gh.G.ref{k, v}) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.fun{+u, +es}:
      (ht, _) = h
      isd.no({Gh.val(sg, Gh.G.fun{u, es}) == Sp.Val.of(Gh.tm(Gh.G.fun{u, es})) : Cd.Val}, El.Term.subst(u, Gh.te(es), 0n), node.isd(u, Gh.te(es), ht), d)
    case Gh.G.par{+k, +v, +xs, +u, +es}:
      isd.no({Gh.val(sg, Gh.G.par{k, v, xs, u, es}) == Sp.Val.of(Gh.rt(Gh.xa(xs), k)) : Cd.Val}, Gh.rt(Gh.xa(xs), k), rt.isd(Gh.xa(xs), k), d)
    case Gh.G.thk{+u, +es}:
      (hr, _) = h
      isd.no({Gh.val(sg, Gh.G.thk{u, es}) == Sp.Val.of(Gh.tm(Gh.G.thk{u, es})) : Cd.Val}, El.Term.subst(u, Gh.te(es), 0n), runs.isd(u, Gh.te(es), hr), d)
    case Gh.G.nil{}:
      K.ff({Cd.Val.nil{} == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.con{+t, +a, +b}:
      K.ff({Gh.val(sg, Gh.G.con{t, a, b}) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.arg{+q, +a, +b}:
      K.ff({Gh.val(sg, Gh.G.arg{q, a, b}) == Cd.Val.opq{} : Cd.Val}, d)

# The bytes of a program
# ----------------------

def bit.d(b: Bool) -> {isd(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.d(n: Nat, w: Word(n)) -> {isd(Pg.Program.word(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          K.and.i(isd(Pg.Program.bit(b)), Bool.and(isd(Pg.Program.word(p, t)), True{}), bit.d(b), K.and.i(isd(Pg.Program.word(p, t)), True{}, word.d(p, t), {==}))

def bytes.d(i: List<&2, Word(8n)>) -> {isd(Pg.Program.bytes(i)) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(isd(Pg.Program.word(8n, b)), Bool.and(isd(Pg.Program.bytes(rest)), True{}), word.d(8n, b), K.and.i(isd(Pg.Program.bytes(rest)), True{}, bytes.d(rest), {==}))
