import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Program/impl.bend as Pg
import ../../Solver/spec.bend as Sv
import ../rewrites.bend as Rw
import ./typed_data.bend as TD
import ./swap_run.bend as SN
import ./quans.bend as QN
import ./run_live.bend as RL

# What a program gives, with swapped calls
# ========================================

# A list of bytes is plain
# ------------------------

def con_some(-p: Nat, ok: Bool, b: Maybe<&2, Bool>, w: Maybe<&2, Word(p)>, h: {K.Maybe.is(Word(1n+p), Pg.Program.unword.con(p, ok, b, w)) == True{} : Bool}) -> {K.Maybe.is(Word(p), w) == True{} : Bool}:
  match ok b w:
    case True{} Some{_} Some{_}:
      {==}
    case True{} Some{_} None{}:
      h
    case True{} None{} +w:
      K.ff({K.Maybe.is(Word(p), w) == ok : Bool}, h)
    case False{} _ +w:
      K.ff({K.Maybe.is(Word(p), w) == True{} : Bool}, h)

def cons_some(ok: Bool, w: Maybe<&2, Word(8n)>, bs: Maybe<&2, List<&2, Word(8n)>>, h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes.con(ok, w, bs)) == True{} : Bool}) -> K.P2({K.Maybe.is(Word(8n), w) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == True{} : Bool}):
  match ok w bs:
    case True{} Some{_} Some{_}:
      ({==}, {==})
    case True{} Some{_} None{}:
      K.ff(K.P2({ok == ok : Bool}, {False{} == ok : Bool}), h)
    case True{} None{} +bs:
      K.ff(K.P2({False{} == ok : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == ok : Bool}), h)
    case False{} +w +bs:
      K.ff(K.P2({K.Maybe.is(Word(8n), w) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == True{} : Bool}), h)

def word0(t: Bk.Term, h: {K.Maybe.is(Word(0n), Pg.Program.unword(0n, t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.App{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Ref{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Ann{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Let{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Typ{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Min{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.All{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Lam{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.App{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Sig{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Tup{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Prj{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Enu{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Lab{_}:
              match b11:
                case Bk.Term.Var{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ref{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ann{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Let{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Typ{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Min{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.All{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lam{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.App{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Sig{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Tup{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Prj{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Enu{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Eql{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rwt{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Mat{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Efq{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Eql{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Rfl{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Rwt{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Quan.Q2{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Prj{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Enu{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Lab{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)

def word(n: Nat, t: Bk.Term, h: {K.Maybe.is(Word(n), Pg.Program.unword(n, t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match n:
    case 0n:
      word0(t, h)
    case 1n++p:
      match t:
        case Bk.Term.Var{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Ref{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Ann{_, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Let{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Typ{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Min{_, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.All{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Lam{_, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.App{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Sig{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Tup{+q11, +a11, +b11}:
          match q11:
            case Bk.Quan.Q0{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Quan.Q1{}:
              match a11:
                case Bk.Term.Var{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ref{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ann{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Let{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Typ{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Min{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.All{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lam{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.App{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Sig{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Tup{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Prj{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Enu{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lab{+k25}:
                  match b11:
                    case Bk.Term.Var{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Ref{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Ann{_, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Let{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Typ{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Min{_, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.All{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Lam{_, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.App{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Sig{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Tup{+q36, +a36, +b36}:
                      match q36:
                        case Bk.Quan.Q0{}:
                          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                        case Bk.Quan.Q1{}:
                          match a36:
                            case Bk.Term.Var{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Ref{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Ann{_, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Let{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Typ{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Min{_, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.All{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Lam{_, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.App{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Sig{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Tup{+q47, +a47, +b47}:
                              match q47:
                                case Bk.Quan.Q0{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                                case Bk.Quan.Q1{}:
                                  match a47:
                                    case Bk.Term.Var{_}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Ref{_}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Ann{_, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Let{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Typ{_}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Min{_, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.All{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Lam{_, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.App{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Sig{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Tup{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Prj{_}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Enu{_}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Lab{+k61}:
                                      match b47:
                                        case Bk.Term.Var{_}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Ref{_}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Ann{_, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Let{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Typ{_}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Min{_, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.All{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Lam{_, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.App{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Sig{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Tup{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Prj{_}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Enu{_}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Lab{+k75}:
                                          match b36:
                                            case Bk.Term.Var{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Ref{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Ann{_, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Let{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Typ{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Min{_, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.All{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Lam{_, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.App{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Sig{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Tup{+q86, +a86, +b86}:
                                              match q86:
                                                case Bk.Quan.Q0{}:
                                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                                case Bk.Quan.Q1{}:
                                                  match b86:
                                                    case Bk.Term.Var{_}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Ref{_}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Ann{_, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Let{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Typ{_}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Min{_, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.All{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Lam{_, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.App{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Sig{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Tup{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Prj{_}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Enu{_}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Lab{+k100}:
                                                      K.and.i(Sv.Term.is_plain(a86), True{}, word(p, a86, con_some(p, Sd.Name.is_eq(k25, Pg.Program.name.wcon()) && Sd.Name.is_eq(k75, Pg.Program.name.unit()) && Sd.Name.is_eq(k100, Pg.Program.name.unit()), Pg.Program.unbit(k61), Pg.Program.unword(p, a86), h)), {==})
                                                    case Bk.Term.Mat{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Efq{}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Eql{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Rfl{}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                    case Bk.Term.Rwt{_, _, _}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q86, a11, Bk.Term.Tup{q86, Bk.Term.Tup{q86, a47, b47}, b36}}) == True{} : Bool}, h)
                                                case Bk.Quan.Q2{}:
                                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Prj{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Enu{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Lab{_}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Mat{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Efq{}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Eql{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Rfl{}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                            case Bk.Term.Rwt{_, _, _}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Mat{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Efq{}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Eql{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Rfl{}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Rwt{_, _, _}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Mat{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Efq{}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Eql{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Rfl{}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Rwt{_, _, _}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Quan.Q2{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Prj{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Enu{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Lab{_}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Mat{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Efq{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Eql{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Rfl{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Term.Rwt{_, _, _}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Quan.Q2{}:
                          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Prj{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Enu{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Lab{_}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Mat{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Efq{}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Eql{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Rfl{}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Term.Rwt{_, _, _}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Mat{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Eql{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rwt{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Quan.Q2{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Prj{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Enu{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Lab{_}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Mat{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Efq{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Eql{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Rfl{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)

def bytes.join(+w: Bk.Term, +r: Bk.Term, h: K.P2({K.Maybe.is(Word(8n), Pg.Program.unword(8n, w)) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(r)) == True{} : Bool}), rec: @h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(r)) == True{} : Bool} -> {Sv.Term.is_plain(r) == True{} : Bool}) -> {Bool.and(Sv.Term.is_plain(w), Bool.and(Sv.Term.is_plain(r), True{})) == True{} : Bool}:
  (hw, hr) = h
  K.and.i(Sv.Term.is_plain(w), Bool.and(Sv.Term.is_plain(r), True{}), word(8n, w, hw), K.and.i(Sv.Term.is_plain(r), True{}, rec(hr), {==}))

# a term that is a list of bytes is plain
def bytes(t: Bk.Term, h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.App{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Ref{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Ann{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Let{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Typ{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Min{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.All{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Lam{_, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.App{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Sig{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Tup{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Prj{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Enu{_}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Lab{+k25}:
              match b11:
                case Bk.Term.Var{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ref{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Ann{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Let{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Typ{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Min{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.All{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lam{_, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.App{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Sig{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                    case Bk.Quan.Q1{}:
                      match b36:
                        case Bk.Term.Var{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Ref{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Ann{_, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Let{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Typ{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Min{_, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.All{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Lam{_, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.App{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Sig{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                            case Bk.Quan.Q1{}:
                              match b47:
                                case Bk.Term.Var{_}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Ref{_}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Ann{_, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Let{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Typ{_}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Min{_, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.All{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Lam{_, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.App{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Sig{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Tup{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Prj{_}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Enu{_}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Lab{+k61}:
                                  bytes.join(a36, a47, cons_some(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unword(8n, a36), Pg.Program.unbytes(a47), h), (h1 => bytes(a47, h1)))
                                case Bk.Term.Mat{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Efq{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Eql{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Rfl{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                                case Bk.Term.Rwt{_, _, _}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{q47, a11, Bk.Term.Tup{q47, a36, b36}}) == True{} : Bool}, h)
                            case Bk.Quan.Q2{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Prj{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Enu{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Lab{_}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Mat{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Efq{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Eql{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Rfl{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                        case Bk.Term.Rwt{_, _, _}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{q36, a11, b11}) == True{} : Bool}, h)
                    case Bk.Quan.Q2{}:
                      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Prj{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Enu{_}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Eql{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
                case Bk.Term.Rwt{_, _, _}:
                  K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Mat{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Efq{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Eql{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Rfl{}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
            case Bk.Term.Rwt{_, _, _}:
              K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
        case Bk.Quan.Q2{}:
          K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Prj{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Enu{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Lab{_}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff({Sv.Term.is_plain(t) == True{} : Bool}, h)

# Terms with no swapped call
# --------------------------

def refl(-rs: List<&2, Sw.Rule>, t: Bk.Term) -> Sw.Swap<rs, t, t>:
  match t:
    case Bk.Term.Var{+z0}:
      Sw.Swap.var{z0, {==}, {==}}
    case Bk.Term.Ref{+z0}:
      Sw.Swap.ref{z0, {==}, {==}}
    case Bk.Term.Ann{+z0, +z1}:
      Sw.Swap.ann{z0, z0, z1, z1, refl(rs, z0), {==}, {==}}
    case Bk.Term.Let{+z0, +z1, +z2}:
      Sw.Swap.lett{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Typ{+z0}:
      Sw.Swap.type{t, t, {==}, {==}, {==}, {==}}
    case Bk.Term.Min{+z0, +z1}:
      Sw.Swap.min{z0, z0, z1, z1, refl(rs, z0), refl(rs, z1), {==}, {==}}
    case Bk.Term.All{+z0, +z1, +z2}:
      Sw.Swap.type{t, t, {==}, {==}, {==}, {==}}
    case Bk.Term.Lam{+z0, +z1}:
      Sw.Swap.lam{z0, z1, z1, refl(rs, z1), {==}, {==}}
    case Bk.Term.App{+z0, +z1, +z2}:
      Sw.Swap.app{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Sw.Swap.type{t, t, {==}, {==}, {==}, {==}}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Sw.Swap.tup{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Prj{+z0}:
      Sw.Swap.prj{z0, z0, refl(rs, z0), {==}, {==}}
    case Bk.Term.Enu{+z0}:
      Sw.Swap.type{t, t, {==}, {==}, {==}, {==}}
    case Bk.Term.Lab{+z0}:
      Sw.Swap.lab{z0, {==}, {==}}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Sw.Swap.mat{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Efq{}:
      Sw.Swap.efq{{==}, {==}}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Sw.Swap.type{t, t, {==}, {==}, {==}, {==}}
    case Bk.Term.Rfl{}:
      Sw.Swap.rfl{{==}, {==}}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Sw.Swap.rwt{z0, z0, z1, z1, z2, z2, refl(rs, z0), refl(rs, z2), {==}, {==}}

# Programs
# --------

# a run of ds that gives the bytes o ends at a value that is the bytes o
type Out<-ds: List<&2, Bk.Def>, -t: Bk.Term, -o: List<&2, Word(8n)>> is Data:
  Out{n: Nat, v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, b: {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}}

def none_some(-J: Type, -o: List<&2, Word(8n)>, h: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> J:
  K.ft(J, (%h : {K.Maybe.is(List<&2, Word(8n)>, _) == False{} : Bool}; {==}))

def out.if(b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -o: List<&2, Word(8n)>, +n: Nat, +v: Bk.Term, e: {Ev.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}, h: {Pg.Program.result.if(b, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Out<ds, t, o>:
  match b:
    case True{}:
      Out{n, v, e, h}
    case False{}:
      none_some(Out<ds, t, o>, o, h)

def out.of(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, -t: Bk.Term, -o: List<&2, Word(8n)>, +n: Nat, e: {Ev.Eval.steps(n, ds, t) == r : Maybe<Bk.Term>}, h: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Out<ds, t, o>:
  match r:
    case None{}:
      none_some(Out<ds, t, o>, o, h)
    case Some{+v}:
      out.if(Ev.Eval.vals(ds, v, False{}), ds, t, o, n, v, e, h)

def out(+ds: List<&2, Bk.Def>, +t: Bk.Term, -o: List<&2, Word(8n)>, h: Sigma<Nat, n => {Pg.Program.result(ds, Ev.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>) -> Out<ds, t, o>:
  match h:
    case (+n, e):
      out.of(Ev.Eval.steps(n, ds, t), ds, t, o, n, {==}, e)

def is_bytes(+v: Bk.Term, -o: List<&2, Word(8n)>, b: {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {Sv.Term.is_plain(v) == True{} : Bool}:
  bytes(v, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.unbytes(v), Some{o}, b) : {K.Maybe.is(List<&2, Word(8n)>, _) == True{} : Bool}; {==}))

# a run to the value v gives its bytes
def runs(+ds: List<&2, Bk.Def>, -t: Bk.Term, +v: Bk.Term, -o: List<&2, Word(8n)>, +b: {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, r: Rw.Runs(ds, t, v)) -> Sigma<Nat, n => {Pg.Program.result(ds, Ev.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match r:
    case (+n, e):
      (n, (%Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(n, ds, t), Some{v}, e) : {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
        %Equal.sym(Bool, Ev.Eval.vals(ds, v, False{}), True{}, SN.plain_vals(ds, v, is_bytes(v, o, b))) : {Pg.Program.result.if(_, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
        b))

def gives(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +t: Bk.Term, -o: List<&2, Word(8n)>, x: Out<ds, t, o>, f: @+u: Bk.Term -> @p: {Sv.Term.is_plain(u) == True{} : Bool} -> Rw.Runs(ds, t, u) -> Rw.Runs(es, t, u)) -> Sigma<Nat, n => {Pg.Program.result(es, Ev.Eval.steps(n, es, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match x:
    case Out{+n, +v, +e, +b}:
      runs(es, t, v, o, b, f(v, is_bytes(v, o, b), (n, e)))

def same(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, +t: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +l: {Cl.Term.is_live(ds, t) == True{} : Bool}, l2: {Cl.Term.is_live(es, t) == True{} : Bool}) -> Sw.Same<ds, rs, es, T, t, t>:
  Sw.Same{t, TD.ConvD.refl(ds, t), p, p, l, l, l2, refl(rs, t)}

# main at any live quantity runs as main at 1
def start_nrm(+q: Bk.Quan, +i: List<&2, Word(8n)>, h: {Ev.Quan.live(q) == True{} : Bool}) -> {QN.nrm(Sw.Main.at(q, i)) == QN.nrm(Pg.Program.start(i)) : Bk.Term}:
  QN.apps(q, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i), h)

def start_live(q: Bk.Quan, +i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, h: {Ev.Quan.live(q) == True{} : Bool}, l: {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}) -> {Cl.Term.is_live(ds, Sw.Main.at(q, i)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({Cl.Term.is_live(ds, Sw.Main.at(q, i)) == True{} : Bool}, h)
    case Bk.Quan.Q1{}:
      l
    case Bk.Quan.Q2{}:
      RL.good.live(ds, Sw.Main.at(q, i), RL.live.good(ds, Pg.Program.start(i), l))

def runs_as(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, -o: List<&2, Word(8n)>, +e: {QN.nrm(t) == QN.nrm(u) : Bk.Term}, h: Sigma<Nat, n => {Pg.Program.result(ds, Ev.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>) -> Sigma<Nat, n => {Pg.Program.result(ds, Ev.Eval.steps(n, ds, u)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match h:
    case (+n, r):
      (n, (%QN.results(n, ds, t, u, e) : {_ == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; r))

# Claim.same_program
def same_program() -> Sw.Claim.same_program():
  +ds => +rs => +es => +book => +q => +lives => +i => +T => +typed => +live => +live2 => +o =>
    +t = {Sw.Main.at(q, i) : Bk.Term}
    +z = {Pg.Program.start(i) : Bk.Term}
    +e = {start_nrm(q, i, lives) : {QN.nrm(t) == QN.nrm(z) : Bk.Term}}
    +d = {Equal.sym(Bk.Term, QN.nrm(t), QN.nrm(z), e) : {QN.nrm(z) == QN.nrm(t) : Bk.Term}}
    +s = {same(ds, rs, es, T, t, typed, start_live(q, i, ds, lives, live), start_live(q, i, es, lives, live2)) : Sw.Same<ds, rs, es, T, t, t>}
    ((h => runs_as(es, t, z, o, e, gives(ds, es, t, o, out(ds, t, o, runs_as(ds, z, t, o, d, h)), (+u => +p => r => SN.forth(ds, rs, es, book, T, t, t, s, u, p, r))))),
     (h => runs_as(ds, t, z, o, e, gives(es, ds, t, o, out(es, t, o, runs_as(es, z, t, o, d, h)), (+u => +p => r => SN.back(ds, rs, es, book, T, t, t, s, u, p, r))))))
