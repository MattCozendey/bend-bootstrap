# Naive: the bytes of a value
# ===========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./ghost.bend as Gh
import ../../../Program/impl.bend as Pg
import ../spec.bend as Sp
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../Select/proofs/terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

# The terms that Term.of gives
# ----------------------------

def nf(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lab{_}:
      t
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, nf(a), nf(b)}
    case Bk.Term.Rfl{}:
      t
    case _:
      Bk.Term.Efq{}

def unword.nf(p: Nat, t: Bk.Term) -> Maybe<&2, Word((1n+p))>:
  Pg.Program.unword(1n+p, nf(t))


def ty.nf(t: Bk.Term, h: Ki.Yes(Gh.is_ty(t))) -> {Bk.Term.Efq{} == nf(t) : Bk.Term}:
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
    case Bk.Term.Var{_}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Ref{_}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.App{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      Ki.ff({t == nf(t) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(t) : Bk.Term}, h)

def node.nf(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> {Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}:
  match t:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Ref{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.App{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)

def runs.nf(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(Gh.runs(t))) -> {Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}:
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
    case Bk.Term.Var{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Efq{}:
      Ki.ff({t == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({Bk.Term.Efq{} == nf(El.Term.subst(t, e, 0n)) : Bk.Term}, h)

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
      -t1: Bk.Term = Bk.Term.Tup{q, Sp.Term.of(Gh.val(sg, a)), Sp.Term.of(Gh.val(sg, b))}
      %of.val(a, sg, ds, ha) : {t1 == Bk.Term.Tup{q, _, nf(Gh.tm(b))} : Bk.Term}
      %of.val(b, sg, ds, hb) : {t1 == Bk.Term.Tup{q, Sp.Term.of(Gh.val(sg, a)), _} : Bk.Term}
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{+u, +es}:
      (ht, _) = h
      node.nf(u, Gh.te(es), ht)
    case Gh.G.par{+k, _, +xs, _, _}:
      {\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> {Bk.Term.Efq{} == nf(Gh.rt(xs2, k)) : Bk.Term}}(Gh.xa(xs))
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

def word.s(+p: Nat, +t: Bk.Term, ih: @+w: Bk.Term -> {Pg.Program.unword(p, nf(w)) == Pg.Program.unword(p, w) : Maybe<&2, Word(p)>}) -> {unword.nf(p, t) == Pg.Program.unword(1n+p, t) : Maybe<&2, Word(1n+p)>}:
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
                                                  Equal.cong(Maybe<&2, Word(p)>, Maybe<&2, Word(1n+p)>, z => Pg.Program.unword.con(p, Te.is_eq.wcon(k) && Te2.is_eq.unit(u1) && Te2.is_eq.unit(u2), Pg.Program.unbit(bt), z), Pg.Program.unword(p, nf(w)), Pg.Program.unword(p, w), ih(w))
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
                                  -t1 = Pg.Program.unbytes.con(Te.is_eq.con(k) && Te2.is_eq.unit(u), Pg.Program.unword(8n, nf(w)), Pg.Program.unbytes(nf(r)))
                                  %word(8n, w) : {t1 == Pg.Program.unbytes.con(Te.is_eq.con(k) && Te2.is_eq.unit(u), _, Pg.Program.unbytes(r)) : Maybe<&2, List<&2, Word(8n)>>}
                                  %bytes(r) : {t1 == Pg.Program.unbytes.con(Te.is_eq.con(k) && Te2.is_eq.unit(u), Pg.Program.unword(8n, nf(w)), _) : Maybe<&2, List<&2, Word(8n)>>}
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
  -t1 = Pg.Program.unbytes(Sp.Term.of(Gh.val(sg, g)))
  %bytes(Gh.tm(g)) : {t1 == _ : Maybe<&2, List<&2, Word(8n)>>}
  %of.val(g, sg, ds, h) : {t1 == Pg.Program.unbytes(_) : Maybe<&2, List<&2, Word(8n)>>}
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
  GD.mk{ht: {Gh.tm(gd(t)) == t : Bk.Term}, hv: {Gh.val(sg, gd(t)) == Sp.Val.of(t) : Cd.Val}, hf: Ki.Yes(Gh.full(gd(t))), hw: Gh.wf(gd(t), ds)}

def or.t(d: Bool, b: Bool, c: Bool, h: Ki.Yes(b), g: Ki.Yes(c)) -> Ki.Yes(Bool.and(Bool.or(d, b), c)):
  match d b c:
    case _ True{} True{}:
      {==}
    case True{} True{} False{}:
      Ki.ff({c == d : Bool}, g)
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      Ki.ff({b == d : Bool}, g)
    case False{} True{} False{}:
      Ki.ff({d == b : Bool}, g)
    case False{} False{} True{}:
      Ki.ff({d == c : Bool}, h)
    case False{} False{} False{}:
      Ki.ff(Ki.Yes(d), h)

def gd.ok(t: Bk.Term, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, +h: Ki.Yes(isd(t))) -> GD<t, sg, ds>:
  match t:
    case Bk.Term.Lab{_}:
      GD.mk{{==}, {==}, {==}, {==}}
    case Bk.Term.Rfl{}:
      GD.mk{{==}, {==}, {==}, {==}}
    case Bk.Term.Tup{+q, +a, +b}:
      -t4: Cd.Val = Cd.Val.tup{q, Gh.val(sg, gd(a)), Gh.val(sg, gd(b))}
      -t3: Bk.Term = Bk.Term.Tup{q, a, b}
      {\{GD.mk: t1 => v1 => f1 => w1 => \{GD.mk: t2 => v2 => f2 => w2 => GD.mk{(%Equal.sym(Bk.Term, Gh.tm(gd(a)), a, t1) : {Bk.Term.Tup{q, _, Gh.tm(gd(b))} == t3 : Bk.Term}; (%Equal.sym(Bk.Term, Gh.tm(gd(b)), b, t2) : {Bk.Term.Tup{q, a, _} == t3 : Bk.Term}; {==} : {Bk.Term.Tup{q, a, Gh.tm(gd(b))} == t3 : Bk.Term}) : {Gh.tm(gd(t3)) == t3 : Bk.Term}), (%v1 : {t4 == Cd.Val.tup{q, _, Sp.Val.of(b)} : Cd.Val}; (%v2 : {t4 == Cd.Val.tup{q, Gh.val(sg, gd(a)), _} : Cd.Val}; {==} : {t4 == Cd.Val.tup{q, Gh.val(sg, gd(a)), Sp.Val.of(b)} : Cd.Val}) : {Gh.val(sg, gd(t3)) == Sp.Val.of(t3) : Cd.Val}), or.t(Cd.Quan.is_dead(q), Gh.full(gd(a)), Gh.full(gd(b)), f1, f2), (w1, w2)}; \{}}; \{}} : @x2: GD<a, sg, ds> -> @y2: GD<b, sg, ds> -> GD<t3, sg, ds>}(gd.ok(a, sg, ds, Ki.and.l(isd(a), isd(b), h)), gd.ok(b, sg, ds, Ki.and.r(isd(a), isd(b), h)))
    case Bk.Term.Var{_}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Ref{_}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Typ{_}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Min{_, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.App{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Prj{_}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Enu{_}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Efq{}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(GD<t, sg, ds>, h)

# a value whose term is data is the value of that term
def ty.isd(t: Bk.Term, h: Ki.Yes(Gh.is_ty(t))) -> {False{} == isd(t) : Bool}:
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
    case Bk.Term.Var{_}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Ref{_}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.App{_, _, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Prj{_}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Efq{}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({False{} == isd(t) : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({False{} == isd(t) : Bool}, h)

def node.isd(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(El.Term.takes(t))) -> {False{} == isd(El.Term.subst(t, e, 0n)) : Bool}:
  match t:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Ref{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.App{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Enu{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)

def runs.isd(t: Bk.Term, -e: List<&2, Bk.Term>, h: Ki.Yes(Gh.runs(t))) -> {False{} == isd(El.Term.subst(t, e, 0n)) : Bool}:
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
    case Bk.Term.Var{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Prj{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Enu{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Efq{}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({False{} == isd(El.Term.subst(t, e, 0n)) : Bool}, h)

def isd.no(-X: Type, -t: Bk.Term, e: {False{} == isd(t) : Bool}, d: Ki.Yes(isd(t))) -> X:
  Ki.ff(X, (%d : {False{} == _ : Bool}; e))

def val.data(g: Gh.G, +sg: Nm.Trie<Nv.Sig>, -ds: List<&2, Bk.Def>, h: Gh.wf(g, ds), +d: Ki.Yes(isd(Gh.tm(g)))) -> {Gh.val(sg, g) == Sp.Val.of(Gh.tm(g)) : Cd.Val}:
  match g:
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{+t}:
      isd.no({Cd.Val.opq{} == Sp.Val.of(t) : Cd.Val}, t, ty.isd(t, h), d)
    case Gh.G.tup{+q, +a, +b}:
      (ha, hb) = h
      %val.data(a, sg, ds, ha, Ki.and.l(isd(Gh.tm(a)), isd(Gh.tm(b)), d)) : {Cd.Val.tup{q, Gh.val(sg, a), Gh.val(sg, b)} == Cd.Val.tup{q, _, Sp.Val.of(Gh.tm(b))} : Cd.Val}
      %val.data(b, sg, ds, hb, Ki.and.r(isd(Gh.tm(a)), isd(Gh.tm(b)), d)) : {Cd.Val.tup{q, Gh.val(sg, a), Gh.val(sg, b)} == Cd.Val.tup{q, Gh.val(sg, a), _} : Cd.Val}
      {==}
    case Gh.G.bad{_}:
      Ki.ff({Gh.val(sg, g) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.ref{_, _}:
      Ki.ff({Gh.val(sg, g) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.fun{+u, +es}:
      (ht, _) = h
      isd.no({Gh.val(sg, g) == Sp.Val.of(Gh.tm(g)) : Cd.Val}, Gh.subst.te(u, es), node.isd(u, Gh.te(es), ht), d)
    case Gh.G.par{+k, +v, +xs, +u, +es}:
      isd.no({Gh.val(sg, g) == Sp.Val.of(Gh.rt(Gh.xa(xs), k)) : Cd.Val}, Gh.rt(Gh.xa(xs), k), {\{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}} : @xs2: List<&2, El.Arg> -> {False{} == isd(Gh.rt(xs2, k)) : Bool}}(Gh.xa(xs)), d)
    case Gh.G.thk{+u, +es}:
      (hr, _) = h
      isd.no({Gh.val(sg, g) == Sp.Val.of(Gh.tm(g)) : Cd.Val}, Gh.subst.te(u, es), runs.isd(u, Gh.te(es), hr), d)
    case Gh.G.nil{}:
      Ki.ff({Cd.Val.nil{} == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.con{_, _, _}:
      Ki.ff({Gh.val(sg, g) == Cd.Val.opq{} : Cd.Val}, d)
    case Gh.G.arg{_, +a, _}:
      Ki.ff({Gh.val(sg, g) == Cd.Val.opq{} : Cd.Val}, d)

def word.d(n: Nat, w: Word(n)) -> Ki.Yes(isd(Pg.Program.word(n, w))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          Ki.and.i(isd(Pg.Program.bit(b)), Bool.and(isd(Pg.Program.word(p, t)), True{}), By.bool(b, b2 => Ki.Yes(isd(Pg.Program.bit(b2))), {==}, {==}), Ki.and.i(isd(Pg.Program.word(p, t)), True{}, word.d(p, t), {==}))

def bytes.d(i: List<&2, Word(8n)>) -> Ki.Yes(isd(Pg.Program.bytes(i))):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Ki.and.i(isd(Pg.Program.word(8n, b)), Bool.and(isd(Pg.Program.bytes(rest)), True{}), word.d(8n, b), Ki.and.i(isd(Pg.Program.bytes(rest)), True{}, bytes.d(rest), {==}))
