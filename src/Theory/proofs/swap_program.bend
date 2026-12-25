import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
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
      K.ff({K.Maybe.is(Word(p), w) == True{} : Bool}, h)
    case False{} _ +w:
      K.ff({K.Maybe.is(Word(p), w) == True{} : Bool}, h)

def cons_some(ok: Bool, w: Maybe<&2, Word(8n)>, bs: Maybe<&2, List<&2, Word(8n)>>, h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes.con(ok, w, bs)) == True{} : Bool}) -> K.P2({K.Maybe.is(Word(8n), w) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == True{} : Bool}):
  match ok w bs:
    case True{} Some{_} Some{_}:
      ({==}, {==})
    case True{} Some{_} None{}:
      K.ff(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case True{} None{} +bs:
      K.ff(K.P2({False{} == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == True{} : Bool}), h)
    case False{} +w +bs:
      K.ff(K.P2({K.Maybe.is(Word(8n), w) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, bs) == True{} : Bool}), h)

def word0(t: Bk.Term, h: {K.Maybe.is(Word(0n), Pg.Program.unword(0n, t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+ya1}:
      K.ff({Sv.Term.is_plain(Bk.Term.Var{ya1}) == True{} : Bool}, h)
    case Bk.Term.Ref{+ya2}:
      K.ff({Sv.Term.is_plain(Bk.Term.Ref{ya2}) == True{} : Bool}, h)
    case Bk.Term.Ann{+ya3, +yb3}:
      K.ff({Sv.Term.is_plain(Bk.Term.Ann{ya3, yb3}) == True{} : Bool}, h)
    case Bk.Term.Let{+ya4, +yb4, +yc4}:
      K.ff({Sv.Term.is_plain(Bk.Term.Let{ya4, yb4, yc4}) == True{} : Bool}, h)
    case Bk.Term.Typ{+ya5}:
      K.ff({Sv.Term.is_plain(Bk.Term.Typ{ya5}) == True{} : Bool}, h)
    case Bk.Term.Min{+ya6, +yb6}:
      K.ff({Sv.Term.is_plain(Bk.Term.Min{ya6, yb6}) == True{} : Bool}, h)
    case Bk.Term.All{+ya7, +yb7, +yc7}:
      K.ff({Sv.Term.is_plain(Bk.Term.All{ya7, yb7, yc7}) == True{} : Bool}, h)
    case Bk.Term.Lam{+ya8, +yb8}:
      K.ff({Sv.Term.is_plain(Bk.Term.Lam{ya8, yb8}) == True{} : Bool}, h)
    case Bk.Term.App{+ya9, +yb9, +yc9}:
      K.ff({Sv.Term.is_plain(Bk.Term.App{ya9, yb9, yc9}) == True{} : Bool}, h)
    case Bk.Term.Sig{+ya10, +yb10, +yc10}:
      K.ff({Sv.Term.is_plain(Bk.Term.Sig{ya10, yb10, yc10}) == True{} : Bool}, h)
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q0{}, a11, b11}) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{+ya12}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya12}, b11}) == True{} : Bool}, h)
            case Bk.Term.Ref{+ya13}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya13}, b11}) == True{} : Bool}, h)
            case Bk.Term.Ann{+ya14, +yb14}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya14, yb14}, b11}) == True{} : Bool}, h)
            case Bk.Term.Let{+ya15, +yb15, +yc15}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya15, yb15, yc15}, b11}) == True{} : Bool}, h)
            case Bk.Term.Typ{+ya16}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya16}, b11}) == True{} : Bool}, h)
            case Bk.Term.Min{+ya17, +yb17}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya17, yb17}, b11}) == True{} : Bool}, h)
            case Bk.Term.All{+ya18, +yb18, +yc18}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya18, yb18, yc18}, b11}) == True{} : Bool}, h)
            case Bk.Term.Lam{+ya19, +yb19}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya19, yb19}, b11}) == True{} : Bool}, h)
            case Bk.Term.App{+ya20, +yb20, +yc20}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya20, yb20, yc20}, b11}) == True{} : Bool}, h)
            case Bk.Term.Sig{+ya21, +yb21, +yc21}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya21, yb21, yc21}, b11}) == True{} : Bool}, h)
            case Bk.Term.Tup{+ya22, +yb22, +yc22}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ya22, yb22, yc22}, b11}) == True{} : Bool}, h)
            case Bk.Term.Prj{+ya23}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya23}, b11}) == True{} : Bool}, h)
            case Bk.Term.Enu{+ya24}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya24}, b11}) == True{} : Bool}, h)
            case Bk.Term.Lab{+k25}:
              match b11:
                case Bk.Term.Var{+ya26}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Var{ya26}}) == True{} : Bool}, h)
                case Bk.Term.Ref{+ya27}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ref{ya27}}) == True{} : Bool}, h)
                case Bk.Term.Ann{+ya28, +yb28}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ann{ya28, yb28}}) == True{} : Bool}, h)
                case Bk.Term.Let{+ya29, +yb29, +yc29}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Let{ya29, yb29, yc29}}) == True{} : Bool}, h)
                case Bk.Term.Typ{+ya30}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Typ{ya30}}) == True{} : Bool}, h)
                case Bk.Term.Min{+ya31, +yb31}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Min{ya31, yb31}}) == True{} : Bool}, h)
                case Bk.Term.All{+ya32, +yb32, +yc32}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.All{ya32, yb32, yc32}}) == True{} : Bool}, h)
                case Bk.Term.Lam{+ya33, +yb33}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lam{ya33, yb33}}) == True{} : Bool}, h)
                case Bk.Term.App{+ya34, +yb34, +yc34}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.App{ya34, yb34, yc34}}) == True{} : Bool}, h)
                case Bk.Term.Sig{+ya35, +yb35, +yc35}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Sig{ya35, yb35, yc35}}) == True{} : Bool}, h)
                case Bk.Term.Tup{+ya36, +yb36, +yc36}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{ya36, yb36, yc36}}) == True{} : Bool}, h)
                case Bk.Term.Prj{+ya37}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Prj{ya37}}) == True{} : Bool}, h)
                case Bk.Term.Enu{+ya38}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Enu{ya38}}) == True{} : Bool}, h)
                case Bk.Term.Lab{+k39}:
                  {==}
                case Bk.Term.Mat{+ya40, +yb40, +yc40}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Mat{ya40, yb40, yc40}}) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Efq{}}) == True{} : Bool}, h)
                case Bk.Term.Eql{+ya42, +yb42, +yc42}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Eql{ya42, yb42, yc42}}) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rfl{}}) == True{} : Bool}, h)
                case Bk.Term.Rwt{+ya44, +yb44, +yc44}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rwt{ya44, yb44, yc44}}) == True{} : Bool}, h)
            case Bk.Term.Mat{+ya45, +yb45, +yc45}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya45, yb45, yc45}, b11}) == True{} : Bool}, h)
            case Bk.Term.Efq{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b11}) == True{} : Bool}, h)
            case Bk.Term.Eql{+ya47, +yb47, +yc47}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya47, yb47, yc47}, b11}) == True{} : Bool}, h)
            case Bk.Term.Rfl{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b11}) == True{} : Bool}, h)
            case Bk.Term.Rwt{+ya49, +yb49, +yc49}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya49, yb49, yc49}, b11}) == True{} : Bool}, h)
        case Bk.Quan.Q2{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q2{}, a11, b11}) == True{} : Bool}, h)
    case Bk.Term.Prj{+ya50}:
      K.ff({Sv.Term.is_plain(Bk.Term.Prj{ya50}) == True{} : Bool}, h)
    case Bk.Term.Enu{+ya51}:
      K.ff({Sv.Term.is_plain(Bk.Term.Enu{ya51}) == True{} : Bool}, h)
    case Bk.Term.Lab{+ya52}:
      K.ff({Sv.Term.is_plain(Bk.Term.Lab{ya52}) == True{} : Bool}, h)
    case Bk.Term.Mat{+ya53, +yb53, +yc53}:
      K.ff({Sv.Term.is_plain(Bk.Term.Mat{ya53, yb53, yc53}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Sv.Term.is_plain(Bk.Term.Efq{}) == True{} : Bool}, h)
    case Bk.Term.Eql{+ya55, +yb55, +yc55}:
      K.ff({Sv.Term.is_plain(Bk.Term.Eql{ya55, yb55, yc55}) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Sv.Term.is_plain(Bk.Term.Rfl{}) == True{} : Bool}, h)
    case Bk.Term.Rwt{+ya57, +yb57, +yc57}:
      K.ff({Sv.Term.is_plain(Bk.Term.Rwt{ya57, yb57, yc57}) == True{} : Bool}, h)

def word(n: Nat, t: Bk.Term, h: {K.Maybe.is(Word(n), Pg.Program.unword(n, t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match n:
    case 0n:
      word0(t, h)
    case 1n++p:
      match t:
        case Bk.Term.Var{+ya1}:
          K.ff({Sv.Term.is_plain(Bk.Term.Var{ya1}) == True{} : Bool}, h)
        case Bk.Term.Ref{+ya2}:
          K.ff({Sv.Term.is_plain(Bk.Term.Ref{ya2}) == True{} : Bool}, h)
        case Bk.Term.Ann{+ya3, +yb3}:
          K.ff({Sv.Term.is_plain(Bk.Term.Ann{ya3, yb3}) == True{} : Bool}, h)
        case Bk.Term.Let{+ya4, +yb4, +yc4}:
          K.ff({Sv.Term.is_plain(Bk.Term.Let{ya4, yb4, yc4}) == True{} : Bool}, h)
        case Bk.Term.Typ{+ya5}:
          K.ff({Sv.Term.is_plain(Bk.Term.Typ{ya5}) == True{} : Bool}, h)
        case Bk.Term.Min{+ya6, +yb6}:
          K.ff({Sv.Term.is_plain(Bk.Term.Min{ya6, yb6}) == True{} : Bool}, h)
        case Bk.Term.All{+ya7, +yb7, +yc7}:
          K.ff({Sv.Term.is_plain(Bk.Term.All{ya7, yb7, yc7}) == True{} : Bool}, h)
        case Bk.Term.Lam{+ya8, +yb8}:
          K.ff({Sv.Term.is_plain(Bk.Term.Lam{ya8, yb8}) == True{} : Bool}, h)
        case Bk.Term.App{+ya9, +yb9, +yc9}:
          K.ff({Sv.Term.is_plain(Bk.Term.App{ya9, yb9, yc9}) == True{} : Bool}, h)
        case Bk.Term.Sig{+ya10, +yb10, +yc10}:
          K.ff({Sv.Term.is_plain(Bk.Term.Sig{ya10, yb10, yc10}) == True{} : Bool}, h)
        case Bk.Term.Tup{+q11, +a11, +b11}:
          match q11:
            case Bk.Quan.Q0{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q0{}, a11, b11}) == True{} : Bool}, h)
            case Bk.Quan.Q1{}:
              match a11:
                case Bk.Term.Var{+ya12}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya12}, b11}) == True{} : Bool}, h)
                case Bk.Term.Ref{+ya13}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya13}, b11}) == True{} : Bool}, h)
                case Bk.Term.Ann{+ya14, +yb14}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya14, yb14}, b11}) == True{} : Bool}, h)
                case Bk.Term.Let{+ya15, +yb15, +yc15}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya15, yb15, yc15}, b11}) == True{} : Bool}, h)
                case Bk.Term.Typ{+ya16}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya16}, b11}) == True{} : Bool}, h)
                case Bk.Term.Min{+ya17, +yb17}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya17, yb17}, b11}) == True{} : Bool}, h)
                case Bk.Term.All{+ya18, +yb18, +yc18}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya18, yb18, yc18}, b11}) == True{} : Bool}, h)
                case Bk.Term.Lam{+ya19, +yb19}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya19, yb19}, b11}) == True{} : Bool}, h)
                case Bk.Term.App{+ya20, +yb20, +yc20}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya20, yb20, yc20}, b11}) == True{} : Bool}, h)
                case Bk.Term.Sig{+ya21, +yb21, +yc21}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya21, yb21, yc21}, b11}) == True{} : Bool}, h)
                case Bk.Term.Tup{+ya22, +yb22, +yc22}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ya22, yb22, yc22}, b11}) == True{} : Bool}, h)
                case Bk.Term.Prj{+ya23}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya23}, b11}) == True{} : Bool}, h)
                case Bk.Term.Enu{+ya24}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya24}, b11}) == True{} : Bool}, h)
                case Bk.Term.Lab{+k25}:
                  match b11:
                    case Bk.Term.Var{+ya26}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Var{ya26}}) == True{} : Bool}, h)
                    case Bk.Term.Ref{+ya27}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ref{ya27}}) == True{} : Bool}, h)
                    case Bk.Term.Ann{+ya28, +yb28}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ann{ya28, yb28}}) == True{} : Bool}, h)
                    case Bk.Term.Let{+ya29, +yb29, +yc29}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Let{ya29, yb29, yc29}}) == True{} : Bool}, h)
                    case Bk.Term.Typ{+ya30}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Typ{ya30}}) == True{} : Bool}, h)
                    case Bk.Term.Min{+ya31, +yb31}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Min{ya31, yb31}}) == True{} : Bool}, h)
                    case Bk.Term.All{+ya32, +yb32, +yc32}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.All{ya32, yb32, yc32}}) == True{} : Bool}, h)
                    case Bk.Term.Lam{+ya33, +yb33}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lam{ya33, yb33}}) == True{} : Bool}, h)
                    case Bk.Term.App{+ya34, +yb34, +yc34}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.App{ya34, yb34, yc34}}) == True{} : Bool}, h)
                    case Bk.Term.Sig{+ya35, +yb35, +yc35}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Sig{ya35, yb35, yc35}}) == True{} : Bool}, h)
                    case Bk.Term.Tup{+q36, +a36, +b36}:
                      match q36:
                        case Bk.Quan.Q0{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q0{}, a36, b36}}) == True{} : Bool}, h)
                        case Bk.Quan.Q1{}:
                          match a36:
                            case Bk.Term.Var{+ya37}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya37}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Ref{+ya38}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya38}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Ann{+ya39, +yb39}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya39, yb39}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Let{+ya40, +yb40, +yc40}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya40, yb40, yc40}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Typ{+ya41}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya41}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Min{+ya42, +yb42}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya42, yb42}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.All{+ya43, +yb43, +yc43}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya43, yb43, yc43}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Lam{+ya44, +yb44}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya44, yb44}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.App{+ya45, +yb45, +yc45}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya45, yb45, yc45}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Sig{+ya46, +yb46, +yc46}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya46, yb46, yc46}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Tup{+q47, +a47, +b47}:
                              match q47:
                                case Bk.Quan.Q0{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q0{}, a47, b47}, b36}}) == True{} : Bool}, h)
                                case Bk.Quan.Q1{}:
                                  match a47:
                                    case Bk.Term.Var{+ya48}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya48}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Ref{+ya49}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya49}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Ann{+ya50, +yb50}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya50, yb50}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Let{+ya51, +yb51, +yc51}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya51, yb51, yc51}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Typ{+ya52}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya52}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Min{+ya53, +yb53}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya53, yb53}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.All{+ya54, +yb54, +yc54}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya54, yb54, yc54}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Lam{+ya55, +yb55}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya55, yb55}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.App{+ya56, +yb56, +yc56}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya56, yb56, yc56}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Sig{+ya57, +yb57, +yc57}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya57, yb57, yc57}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Tup{+ya58, +yb58, +yc58}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ya58, yb58, yc58}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Prj{+ya59}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya59}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Enu{+ya60}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya60}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Lab{+k61}:
                                      match b47:
                                        case Bk.Term.Var{+ya62}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Var{ya62}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Ref{+ya63}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Ref{ya63}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Ann{+ya64, +yb64}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Ann{ya64, yb64}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Let{+ya65, +yb65, +yc65}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Let{ya65, yb65, yc65}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Typ{+ya66}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Typ{ya66}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Min{+ya67, +yb67}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Min{ya67, yb67}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.All{+ya68, +yb68, +yc68}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.All{ya68, yb68, yc68}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Lam{+ya69, +yb69}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lam{ya69, yb69}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.App{+ya70, +yb70, +yc70}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.App{ya70, yb70, yc70}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Sig{+ya71, +yb71, +yc71}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Sig{ya71, yb71, yc71}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Tup{+ya72, +yb72, +yc72}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Tup{ya72, yb72, yc72}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Prj{+ya73}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Prj{ya73}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Enu{+ya74}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Enu{ya74}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Lab{+k75}:
                                          match b36:
                                            case Bk.Term.Var{+ya76}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Var{ya76}}}) == True{} : Bool}, h)
                                            case Bk.Term.Ref{+ya77}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Ref{ya77}}}) == True{} : Bool}, h)
                                            case Bk.Term.Ann{+ya78, +yb78}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Ann{ya78, yb78}}}) == True{} : Bool}, h)
                                            case Bk.Term.Let{+ya79, +yb79, +yc79}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Let{ya79, yb79, yc79}}}) == True{} : Bool}, h)
                                            case Bk.Term.Typ{+ya80}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Typ{ya80}}}) == True{} : Bool}, h)
                                            case Bk.Term.Min{+ya81, +yb81}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Min{ya81, yb81}}}) == True{} : Bool}, h)
                                            case Bk.Term.All{+ya82, +yb82, +yc82}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.All{ya82, yb82, yc82}}}) == True{} : Bool}, h)
                                            case Bk.Term.Lam{+ya83, +yb83}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Lam{ya83, yb83}}}) == True{} : Bool}, h)
                                            case Bk.Term.App{+ya84, +yb84, +yc84}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.App{ya84, yb84, yc84}}}) == True{} : Bool}, h)
                                            case Bk.Term.Sig{+ya85, +yb85, +yc85}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Sig{ya85, yb85, yc85}}}) == True{} : Bool}, h)
                                            case Bk.Term.Tup{+q86, +a86, +b86}:
                                              match q86:
                                                case Bk.Quan.Q0{}:
                                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q0{}, a86, b86}}}) == True{} : Bool}, h)
                                                case Bk.Quan.Q1{}:
                                                  match b86:
                                                    case Bk.Term.Var{+ya87}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Var{ya87}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Ref{+ya88}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Ref{ya88}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Ann{+ya89, +yb89}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Ann{ya89, yb89}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Let{+ya90, +yb90, +yc90}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Let{ya90, yb90, yc90}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Typ{+ya91}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Typ{ya91}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Min{+ya92, +yb92}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Min{ya92, yb92}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.All{+ya93, +yb93, +yc93}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.All{ya93, yb93, yc93}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Lam{+ya94, +yb94}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Lam{ya94, yb94}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.App{+ya95, +yb95, +yc95}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.App{ya95, yb95, yc95}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Sig{+ya96, +yb96, +yc96}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Sig{ya96, yb96, yc96}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Tup{+ya97, +yb97, +yc97}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Tup{ya97, yb97, yc97}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Prj{+ya98}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Prj{ya98}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Enu{+ya99}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Enu{ya99}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Lab{+k100}:
                                                      K.and.i(Sv.Term.is_plain(a86), True{}, word(p, a86, con_some(p, Sd.Name.is_eq(k25, Pg.Program.name.wcon()) && Sd.Name.is_eq(k75, Pg.Program.name.unit()) && Sd.Name.is_eq(k100, Pg.Program.name.unit()), Pg.Program.unbit(k61), Pg.Program.unword(p, a86), h)), {==})
                                                    case Bk.Term.Mat{+ya101, +yb101, +yc101}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Mat{ya101, yb101, yc101}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Efq{}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Efq{}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Eql{+ya103, +yb103, +yc103}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Eql{ya103, yb103, yc103}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Rfl{}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Rfl{}}}}) == True{} : Bool}, h)
                                                    case Bk.Term.Rwt{+ya105, +yb105, +yc105}:
                                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q1{}, a86, Bk.Term.Rwt{ya105, yb105, yc105}}}}) == True{} : Bool}, h)
                                                case Bk.Quan.Q2{}:
                                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Tup{Bk.Quan.Q2{}, a86, b86}}}) == True{} : Bool}, h)
                                            case Bk.Term.Prj{+ya106}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Prj{ya106}}}) == True{} : Bool}, h)
                                            case Bk.Term.Enu{+ya107}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Enu{ya107}}}) == True{} : Bool}, h)
                                            case Bk.Term.Lab{+ya108}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Lab{ya108}}}) == True{} : Bool}, h)
                                            case Bk.Term.Mat{+ya109, +yb109, +yc109}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Mat{ya109, yb109, yc109}}}) == True{} : Bool}, h)
                                            case Bk.Term.Efq{}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Efq{}}}) == True{} : Bool}, h)
                                            case Bk.Term.Eql{+ya111, +yb111, +yc111}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Eql{ya111, yb111, yc111}}}) == True{} : Bool}, h)
                                            case Bk.Term.Rfl{}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Rfl{}}}) == True{} : Bool}, h)
                                            case Bk.Term.Rwt{+ya113, +yb113, +yc113}:
                                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Lab{k75}}, Bk.Term.Rwt{ya113, yb113, yc113}}}) == True{} : Bool}, h)
                                        case Bk.Term.Mat{+ya114, +yb114, +yc114}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Mat{ya114, yb114, yc114}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Efq{}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Efq{}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Eql{+ya116, +yb116, +yc116}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Eql{ya116, yb116, yc116}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Rfl{}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Rfl{}}, b36}}) == True{} : Bool}, h)
                                        case Bk.Term.Rwt{+ya118, +yb118, +yc118}:
                                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k61}, Bk.Term.Rwt{ya118, yb118, yc118}}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Mat{+ya119, +yb119, +yc119}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya119, yb119, yc119}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Efq{}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Eql{+ya121, +yb121, +yc121}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya121, yb121, yc121}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Rfl{}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b47}, b36}}) == True{} : Bool}, h)
                                    case Bk.Term.Rwt{+ya123, +yb123, +yc123}:
                                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya123, yb123, yc123}, b47}, b36}}) == True{} : Bool}, h)
                                case Bk.Quan.Q2{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q2{}, a47, b47}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Prj{+ya124}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya124}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Enu{+ya125}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya125}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Lab{+ya126}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{ya126}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Mat{+ya127, +yb127, +yc127}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya127, yb127, yc127}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Efq{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Eql{+ya129, +yb129, +yc129}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya129, yb129, yc129}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Rfl{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b36}}) == True{} : Bool}, h)
                            case Bk.Term.Rwt{+ya131, +yb131, +yc131}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya131, yb131, yc131}, b36}}) == True{} : Bool}, h)
                        case Bk.Quan.Q2{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q2{}, a36, b36}}) == True{} : Bool}, h)
                    case Bk.Term.Prj{+ya132}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Prj{ya132}}) == True{} : Bool}, h)
                    case Bk.Term.Enu{+ya133}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Enu{ya133}}) == True{} : Bool}, h)
                    case Bk.Term.Lab{+ya134}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lab{ya134}}) == True{} : Bool}, h)
                    case Bk.Term.Mat{+ya135, +yb135, +yc135}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Mat{ya135, yb135, yc135}}) == True{} : Bool}, h)
                    case Bk.Term.Efq{}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Efq{}}) == True{} : Bool}, h)
                    case Bk.Term.Eql{+ya137, +yb137, +yc137}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Eql{ya137, yb137, yc137}}) == True{} : Bool}, h)
                    case Bk.Term.Rfl{}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rfl{}}) == True{} : Bool}, h)
                    case Bk.Term.Rwt{+ya139, +yb139, +yc139}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rwt{ya139, yb139, yc139}}) == True{} : Bool}, h)
                case Bk.Term.Mat{+ya140, +yb140, +yc140}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya140, yb140, yc140}, b11}) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b11}) == True{} : Bool}, h)
                case Bk.Term.Eql{+ya142, +yb142, +yc142}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya142, yb142, yc142}, b11}) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b11}) == True{} : Bool}, h)
                case Bk.Term.Rwt{+ya144, +yb144, +yc144}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya144, yb144, yc144}, b11}) == True{} : Bool}, h)
            case Bk.Quan.Q2{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q2{}, a11, b11}) == True{} : Bool}, h)
        case Bk.Term.Prj{+ya145}:
          K.ff({Sv.Term.is_plain(Bk.Term.Prj{ya145}) == True{} : Bool}, h)
        case Bk.Term.Enu{+ya146}:
          K.ff({Sv.Term.is_plain(Bk.Term.Enu{ya146}) == True{} : Bool}, h)
        case Bk.Term.Lab{+ya147}:
          K.ff({Sv.Term.is_plain(Bk.Term.Lab{ya147}) == True{} : Bool}, h)
        case Bk.Term.Mat{+ya148, +yb148, +yc148}:
          K.ff({Sv.Term.is_plain(Bk.Term.Mat{ya148, yb148, yc148}) == True{} : Bool}, h)
        case Bk.Term.Efq{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Efq{}) == True{} : Bool}, h)
        case Bk.Term.Eql{+ya150, +yb150, +yc150}:
          K.ff({Sv.Term.is_plain(Bk.Term.Eql{ya150, yb150, yc150}) == True{} : Bool}, h)
        case Bk.Term.Rfl{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Rfl{}) == True{} : Bool}, h)
        case Bk.Term.Rwt{+ya152, +yb152, +yc152}:
          K.ff({Sv.Term.is_plain(Bk.Term.Rwt{ya152, yb152, yc152}) == True{} : Bool}, h)

def bytes.join(+w: Bk.Term, +r: Bk.Term, h: K.P2({K.Maybe.is(Word(8n), Pg.Program.unword(8n, w)) == True{} : Bool}, {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(r)) == True{} : Bool}), rec: @h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(r)) == True{} : Bool} -> {Sv.Term.is_plain(r) == True{} : Bool}) -> {Bool.and(Sv.Term.is_plain(w), Bool.and(Sv.Term.is_plain(r), True{})) == True{} : Bool}:
  (hw, hr) = h
  K.and.i(Sv.Term.is_plain(w), Bool.and(Sv.Term.is_plain(r), True{}), word(8n, w, hw), K.and.i(Sv.Term.is_plain(r), True{}, rec(hr), {==}))

# a term that is a list of bytes is plain
def bytes(t: Bk.Term, h: {K.Maybe.is(List<&2, Word(8n)>, Pg.Program.unbytes(t)) == True{} : Bool}) -> {Sv.Term.is_plain(t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+ya1}:
      K.ff({Sv.Term.is_plain(Bk.Term.Var{ya1}) == True{} : Bool}, h)
    case Bk.Term.Ref{+ya2}:
      K.ff({Sv.Term.is_plain(Bk.Term.Ref{ya2}) == True{} : Bool}, h)
    case Bk.Term.Ann{+ya3, +yb3}:
      K.ff({Sv.Term.is_plain(Bk.Term.Ann{ya3, yb3}) == True{} : Bool}, h)
    case Bk.Term.Let{+ya4, +yb4, +yc4}:
      K.ff({Sv.Term.is_plain(Bk.Term.Let{ya4, yb4, yc4}) == True{} : Bool}, h)
    case Bk.Term.Typ{+ya5}:
      K.ff({Sv.Term.is_plain(Bk.Term.Typ{ya5}) == True{} : Bool}, h)
    case Bk.Term.Min{+ya6, +yb6}:
      K.ff({Sv.Term.is_plain(Bk.Term.Min{ya6, yb6}) == True{} : Bool}, h)
    case Bk.Term.All{+ya7, +yb7, +yc7}:
      K.ff({Sv.Term.is_plain(Bk.Term.All{ya7, yb7, yc7}) == True{} : Bool}, h)
    case Bk.Term.Lam{+ya8, +yb8}:
      K.ff({Sv.Term.is_plain(Bk.Term.Lam{ya8, yb8}) == True{} : Bool}, h)
    case Bk.Term.App{+ya9, +yb9, +yc9}:
      K.ff({Sv.Term.is_plain(Bk.Term.App{ya9, yb9, yc9}) == True{} : Bool}, h)
    case Bk.Term.Sig{+ya10, +yb10, +yc10}:
      K.ff({Sv.Term.is_plain(Bk.Term.Sig{ya10, yb10, yc10}) == True{} : Bool}, h)
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q0{}, a11, b11}) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          match a11:
            case Bk.Term.Var{+ya12}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{ya12}, b11}) == True{} : Bool}, h)
            case Bk.Term.Ref{+ya13}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{ya13}, b11}) == True{} : Bool}, h)
            case Bk.Term.Ann{+ya14, +yb14}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{ya14, yb14}, b11}) == True{} : Bool}, h)
            case Bk.Term.Let{+ya15, +yb15, +yc15}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{ya15, yb15, yc15}, b11}) == True{} : Bool}, h)
            case Bk.Term.Typ{+ya16}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{ya16}, b11}) == True{} : Bool}, h)
            case Bk.Term.Min{+ya17, +yb17}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{ya17, yb17}, b11}) == True{} : Bool}, h)
            case Bk.Term.All{+ya18, +yb18, +yc18}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{ya18, yb18, yc18}, b11}) == True{} : Bool}, h)
            case Bk.Term.Lam{+ya19, +yb19}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{ya19, yb19}, b11}) == True{} : Bool}, h)
            case Bk.Term.App{+ya20, +yb20, +yc20}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{ya20, yb20, yc20}, b11}) == True{} : Bool}, h)
            case Bk.Term.Sig{+ya21, +yb21, +yc21}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{ya21, yb21, yc21}, b11}) == True{} : Bool}, h)
            case Bk.Term.Tup{+ya22, +yb22, +yc22}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{ya22, yb22, yc22}, b11}) == True{} : Bool}, h)
            case Bk.Term.Prj{+ya23}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{ya23}, b11}) == True{} : Bool}, h)
            case Bk.Term.Enu{+ya24}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{ya24}, b11}) == True{} : Bool}, h)
            case Bk.Term.Lab{+k25}:
              match b11:
                case Bk.Term.Var{+ya26}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Var{ya26}}) == True{} : Bool}, h)
                case Bk.Term.Ref{+ya27}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ref{ya27}}) == True{} : Bool}, h)
                case Bk.Term.Ann{+ya28, +yb28}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Ann{ya28, yb28}}) == True{} : Bool}, h)
                case Bk.Term.Let{+ya29, +yb29, +yc29}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Let{ya29, yb29, yc29}}) == True{} : Bool}, h)
                case Bk.Term.Typ{+ya30}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Typ{ya30}}) == True{} : Bool}, h)
                case Bk.Term.Min{+ya31, +yb31}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Min{ya31, yb31}}) == True{} : Bool}, h)
                case Bk.Term.All{+ya32, +yb32, +yc32}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.All{ya32, yb32, yc32}}) == True{} : Bool}, h)
                case Bk.Term.Lam{+ya33, +yb33}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Lam{ya33, yb33}}) == True{} : Bool}, h)
                case Bk.Term.App{+ya34, +yb34, +yc34}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.App{ya34, yb34, yc34}}) == True{} : Bool}, h)
                case Bk.Term.Sig{+ya35, +yb35, +yc35}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Sig{ya35, yb35, yc35}}) == True{} : Bool}, h)
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q0{}, a36, b36}}) == True{} : Bool}, h)
                    case Bk.Quan.Q1{}:
                      match b36:
                        case Bk.Term.Var{+ya37}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Var{ya37}}}) == True{} : Bool}, h)
                        case Bk.Term.Ref{+ya38}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Ref{ya38}}}) == True{} : Bool}, h)
                        case Bk.Term.Ann{+ya39, +yb39}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Ann{ya39, yb39}}}) == True{} : Bool}, h)
                        case Bk.Term.Let{+ya40, +yb40, +yc40}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Let{ya40, yb40, yc40}}}) == True{} : Bool}, h)
                        case Bk.Term.Typ{+ya41}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Typ{ya41}}}) == True{} : Bool}, h)
                        case Bk.Term.Min{+ya42, +yb42}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Min{ya42, yb42}}}) == True{} : Bool}, h)
                        case Bk.Term.All{+ya43, +yb43, +yc43}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.All{ya43, yb43, yc43}}}) == True{} : Bool}, h)
                        case Bk.Term.Lam{+ya44, +yb44}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Lam{ya44, yb44}}}) == True{} : Bool}, h)
                        case Bk.Term.App{+ya45, +yb45, +yc45}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.App{ya45, yb45, yc45}}}) == True{} : Bool}, h)
                        case Bk.Term.Sig{+ya46, +yb46, +yc46}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Sig{ya46, yb46, yc46}}}) == True{} : Bool}, h)
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q0{}, a47, b47}}}) == True{} : Bool}, h)
                            case Bk.Quan.Q1{}:
                              match b47:
                                case Bk.Term.Var{+ya48}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Var{ya48}}}}) == True{} : Bool}, h)
                                case Bk.Term.Ref{+ya49}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Ref{ya49}}}}) == True{} : Bool}, h)
                                case Bk.Term.Ann{+ya50, +yb50}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Ann{ya50, yb50}}}}) == True{} : Bool}, h)
                                case Bk.Term.Let{+ya51, +yb51, +yc51}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Let{ya51, yb51, yc51}}}}) == True{} : Bool}, h)
                                case Bk.Term.Typ{+ya52}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Typ{ya52}}}}) == True{} : Bool}, h)
                                case Bk.Term.Min{+ya53, +yb53}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Min{ya53, yb53}}}}) == True{} : Bool}, h)
                                case Bk.Term.All{+ya54, +yb54, +yc54}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.All{ya54, yb54, yc54}}}}) == True{} : Bool}, h)
                                case Bk.Term.Lam{+ya55, +yb55}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Lam{ya55, yb55}}}}) == True{} : Bool}, h)
                                case Bk.Term.App{+ya56, +yb56, +yc56}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.App{ya56, yb56, yc56}}}}) == True{} : Bool}, h)
                                case Bk.Term.Sig{+ya57, +yb57, +yc57}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Sig{ya57, yb57, yc57}}}}) == True{} : Bool}, h)
                                case Bk.Term.Tup{+ya58, +yb58, +yc58}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Tup{ya58, yb58, yc58}}}}) == True{} : Bool}, h)
                                case Bk.Term.Prj{+ya59}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Prj{ya59}}}}) == True{} : Bool}, h)
                                case Bk.Term.Enu{+ya60}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Enu{ya60}}}}) == True{} : Bool}, h)
                                case Bk.Term.Lab{+k61}:
                                  bytes.join(a36, a47, cons_some(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unword(8n, a36), Pg.Program.unbytes(a47), h), (h1 => bytes(a47, h1)))
                                case Bk.Term.Mat{+ya62, +yb62, +yc62}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Mat{ya62, yb62, yc62}}}}) == True{} : Bool}, h)
                                case Bk.Term.Efq{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Efq{}}}}) == True{} : Bool}, h)
                                case Bk.Term.Eql{+ya64, +yb64, +yc64}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Eql{ya64, yb64, yc64}}}}) == True{} : Bool}, h)
                                case Bk.Term.Rfl{}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Rfl{}}}}) == True{} : Bool}, h)
                                case Bk.Term.Rwt{+ya66, +yb66, +yc66}:
                                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q1{}, a47, Bk.Term.Rwt{ya66, yb66, yc66}}}}) == True{} : Bool}, h)
                            case Bk.Quan.Q2{}:
                              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Tup{Bk.Quan.Q2{}, a47, b47}}}) == True{} : Bool}, h)
                        case Bk.Term.Prj{+ya67}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Prj{ya67}}}) == True{} : Bool}, h)
                        case Bk.Term.Enu{+ya68}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Enu{ya68}}}) == True{} : Bool}, h)
                        case Bk.Term.Lab{+ya69}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Lab{ya69}}}) == True{} : Bool}, h)
                        case Bk.Term.Mat{+ya70, +yb70, +yc70}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Mat{ya70, yb70, yc70}}}) == True{} : Bool}, h)
                        case Bk.Term.Efq{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Efq{}}}) == True{} : Bool}, h)
                        case Bk.Term.Eql{+ya72, +yb72, +yc72}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Eql{ya72, yb72, yc72}}}) == True{} : Bool}, h)
                        case Bk.Term.Rfl{}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Rfl{}}}) == True{} : Bool}, h)
                        case Bk.Term.Rwt{+ya74, +yb74, +yc74}:
                          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q1{}, a36, Bk.Term.Rwt{ya74, yb74, yc74}}}) == True{} : Bool}, h)
                    case Bk.Quan.Q2{}:
                      K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Tup{Bk.Quan.Q2{}, a36, b36}}) == True{} : Bool}, h)
                case Bk.Term.Prj{+ya75}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Prj{ya75}}) == True{} : Bool}, h)
                case Bk.Term.Enu{+ya76}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Enu{ya76}}) == True{} : Bool}, h)
                case Bk.Term.Lab{+k77}:
                  {==}
                case Bk.Term.Mat{+ya78, +yb78, +yc78}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Mat{ya78, yb78, yc78}}) == True{} : Bool}, h)
                case Bk.Term.Efq{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Efq{}}) == True{} : Bool}, h)
                case Bk.Term.Eql{+ya80, +yb80, +yc80}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Eql{ya80, yb80, yc80}}) == True{} : Bool}, h)
                case Bk.Term.Rfl{}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rfl{}}) == True{} : Bool}, h)
                case Bk.Term.Rwt{+ya82, +yb82, +yc82}:
                  K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k25}, Bk.Term.Rwt{ya82, yb82, yc82}}) == True{} : Bool}, h)
            case Bk.Term.Mat{+ya83, +yb83, +yc83}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{ya83, yb83, yc83}, b11}) == True{} : Bool}, h)
            case Bk.Term.Efq{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b11}) == True{} : Bool}, h)
            case Bk.Term.Eql{+ya85, +yb85, +yc85}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{ya85, yb85, yc85}, b11}) == True{} : Bool}, h)
            case Bk.Term.Rfl{}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b11}) == True{} : Bool}, h)
            case Bk.Term.Rwt{+ya87, +yb87, +yc87}:
              K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{ya87, yb87, yc87}, b11}) == True{} : Bool}, h)
        case Bk.Quan.Q2{}:
          K.ff({Sv.Term.is_plain(Bk.Term.Tup{Bk.Quan.Q2{}, a11, b11}) == True{} : Bool}, h)
    case Bk.Term.Prj{+ya88}:
      K.ff({Sv.Term.is_plain(Bk.Term.Prj{ya88}) == True{} : Bool}, h)
    case Bk.Term.Enu{+ya89}:
      K.ff({Sv.Term.is_plain(Bk.Term.Enu{ya89}) == True{} : Bool}, h)
    case Bk.Term.Lab{+ya90}:
      K.ff({Sv.Term.is_plain(Bk.Term.Lab{ya90}) == True{} : Bool}, h)
    case Bk.Term.Mat{+ya91, +yb91, +yc91}:
      K.ff({Sv.Term.is_plain(Bk.Term.Mat{ya91, yb91, yc91}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Sv.Term.is_plain(Bk.Term.Efq{}) == True{} : Bool}, h)
    case Bk.Term.Eql{+ya93, +yb93, +yc93}:
      K.ff({Sv.Term.is_plain(Bk.Term.Eql{ya93, yb93, yc93}) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Sv.Term.is_plain(Bk.Term.Rfl{}) == True{} : Bool}, h)
    case Bk.Term.Rwt{+ya95, +yb95, +yc95}:
      K.ff({Sv.Term.is_plain(Bk.Term.Rwt{ya95, yb95, yc95}) == True{} : Bool}, h)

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
      Sw.Swap.type{Bk.Term.Typ{z0}, Bk.Term.Typ{z0}, {==}, {==}, {==}, {==}}
    case Bk.Term.Min{+z0, +z1}:
      Sw.Swap.min{z0, z0, z1, z1, refl(rs, z0), refl(rs, z1), {==}, {==}}
    case Bk.Term.All{+z0, +z1, +z2}:
      Sw.Swap.type{Bk.Term.All{z0, z1, z2}, Bk.Term.All{z0, z1, z2}, {==}, {==}, {==}, {==}}
    case Bk.Term.Lam{+z0, +z1}:
      Sw.Swap.lam{z0, z1, z1, refl(rs, z1), {==}, {==}}
    case Bk.Term.App{+z0, +z1, +z2}:
      Sw.Swap.app{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Sw.Swap.type{Bk.Term.Sig{z0, z1, z2}, Bk.Term.Sig{z0, z1, z2}, {==}, {==}, {==}, {==}}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Sw.Swap.tup{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Prj{+z0}:
      Sw.Swap.prj{z0, z0, refl(rs, z0), {==}, {==}}
    case Bk.Term.Enu{+z0}:
      Sw.Swap.type{Bk.Term.Enu{z0}, Bk.Term.Enu{z0}, {==}, {==}, {==}, {==}}
    case Bk.Term.Lab{+z0}:
      Sw.Swap.lab{z0, {==}, {==}}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Sw.Swap.mat{z0, z1, z1, z2, z2, refl(rs, z1), refl(rs, z2), {==}, {==}}
    case Bk.Term.Efq{}:
      Sw.Swap.efq{{==}, {==}}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Sw.Swap.type{Bk.Term.Eql{z0, z1, z2}, Bk.Term.Eql{z0, z1, z2}, {==}, {==}, {==}, {==}}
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
      K.ff({Cl.Term.is_live(ds, Sw.Main.at(Bk.Quan.Q0{}, i)) == True{} : Bool}, h)
    case Bk.Quan.Q1{}:
      l
    case Bk.Quan.Q2{}:
      RL.good.live(ds, Sw.Main.at(Bk.Quan.Q2{}, i), RL.live.good(ds, Pg.Program.start(i), l))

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
