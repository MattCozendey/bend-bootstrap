# The free indexes of a term, as bits
# ===================================
#
# Statements for the row field FV (one per stored term): Term.fv is what FV must hold (L1, beside Rowed.cl), and a clear
# bit says that the index is not in the term (L2). Bit k is the index k for k < 31; bit 31 says that an index of 31 or more
# may be there. Under d binders a part's bits go down by d, and bit 31 also fills the d bits below it, which it may now
# stand for: past 31 binders the bits only say "may be", never a wrong "not there".

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ./meaning.bend as Mg
import ./subst_bits.bend as Bi
import ./fv_bits.bend as Bt

# the bit of the index j
def Fv.bit(+j: Nat) -> U32:
  Bool.pick(U32, Nat.is_lt(j, 31n), U32.shln(1, j), 2147483648)

# the bits x of a part under d binders, as the term around it has them
def Fv.down(+x: U32, +d: Nat) -> U32:
  U32.or(U32.shrn(x, d), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, d))))

def Term.fv(T: Bk.Term) -> U32:
  match T:
    case Bk.Term.Var{j}:
      Fv.bit(j)
    case Bk.Term.Ref{_}:
      0
    case Bk.Term.Ann{x, A}:
      U32.or(Term.fv(x), Term.fv(A))
    case Bk.Term.Let{_, v, f}:
      U32.or(Term.fv(v), Fv.down(Term.fv(f), 1n))
    case Bk.Term.Typ{q}:
      Term.fv(q)
    case Bk.Term.Min{a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.All{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Lam{_, f}:
      Fv.down(Term.fv(f), 1n)
    case Bk.Term.App{_, f, x}:
      U32.or(Term.fv(f), Term.fv(x))
    case Bk.Term.Sig{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Tup{_, a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.Prj{h}:
      Term.fv(h)
    case Bk.Term.Enu{_}:
      0
    case Bk.Term.Lab{_}:
      0
    case Bk.Term.Mat{_, h, m}:
      U32.or(Term.fv(h), Term.fv(m))
    case Bk.Term.Efq{}:
      0
    case Bk.Term.Eql{a, b, A}:
      U32.or(Term.fv(a), U32.or(Term.fv(b), Term.fv(A)))
    case Bk.Term.Rfl{}:
      0
    case Bk.Term.Rwt{e, P, f}:
      U32.or(Term.fv(e), U32.or(Fv.down(Term.fv(P), 2n), Term.fv(f)))

# whether the bit i of x is clear
def Fv.clear(+x: U32, +i: Nat) -> Bool:
  U32.is_zero(U32.and(x, U32.shln(1, i)))

# L1: the row of a stored term holds its bits. It goes into Mg.Rowed beside cl, once the row model has the field fv:
#   fv: {fv == Term.fv(T) : U32}
# and each Mk.* of the store keeps it (the store's proofs, as for cl)
def L1(-fv: U32, -T: Bk.Term) -> Data:
  {fv == Term.fv(T) : U32}

# Proof of L2
# -----------

# L2 for any index: bit 31 stands for every index from 31 on
def lacks_bit(+j: Nat) -> {Bi.UBit(Fv.bit(j), Nat.min(j, 31n)) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n++j:
      match j:
        case 0n:
          {==}
        case 1n++j:
          match j:
            case 0n:
              {==}
            case 1n++j:
              match j:
                case 0n:
                  {==}
                case 1n++j:
                  match j:
                    case 0n:
                      {==}
                    case 1n++j:
                      match j:
                        case 0n:
                          {==}
                        case 1n++j:
                          match j:
                            case 0n:
                              {==}
                            case 1n++j:
                              match j:
                                case 0n:
                                  {==}
                                case 1n++j:
                                  match j:
                                    case 0n:
                                      {==}
                                    case 1n++j:
                                      match j:
                                        case 0n:
                                          {==}
                                        case 1n++j:
                                          match j:
                                            case 0n:
                                              {==}
                                            case 1n++j:
                                              match j:
                                                case 0n:
                                                  {==}
                                                case 1n++j:
                                                  match j:
                                                    case 0n:
                                                      {==}
                                                    case 1n++j:
                                                      match j:
                                                        case 0n:
                                                          {==}
                                                        case 1n++j:
                                                          match j:
                                                            case 0n:
                                                              {==}
                                                            case 1n++j:
                                                              match j:
                                                                case 0n:
                                                                  {==}
                                                                case 1n++j:
                                                                  match j:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n++j:
                                                                      match j:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n++j:
                                                                          match j:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n++j:
                                                                              match j:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n++j:
                                                                                  match j:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n++j:
                                                                                      match j:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n++j:
                                                                                          match j:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n++j:
                                                                                              match j:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n++j:
                                                                                                  match j:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n++j:
                                                                                                      match j:
                                                                                                        case 0n:
                                                                                                          {==}
                                                                                                        case 1n++j:
                                                                                                          match j:
                                                                                                            case 0n:
                                                                                                              {==}
                                                                                                            case 1n++j:
                                                                                                              match j:
                                                                                                                case 0n:
                                                                                                                  {==}
                                                                                                                case 1n++j:
                                                                                                                  match j:
                                                                                                                    case 0n:
                                                                                                                      {==}
                                                                                                                    case 1n++j:
                                                                                                                      match j:
                                                                                                                        case 0n:
                                                                                                                          {==}
                                                                                                                        case 1n++j:
                                                                                                                          match j:
                                                                                                                            case 0n:
                                                                                                                              {==}
                                                                                                                            case 1n++j:
                                                                                                                              match j:
                                                                                                                                case 0n:
                                                                                                                                  {==}
                                                                                                                                case 1n++j:
                                                                                                                                  {==}

def down_shr1(+x: U32, +k: Nat, h: {Bi.UBit(Fv.down(x, 1n), k) == False{} : Bool}) -> {Bi.UBit(x, 1n+k) == False{} : Bool}:
  Equal.trans(Bool, Bi.UBit(x, 1n+k), Bi.UBit(U32.shr(x), k), False{}, Equal.sym(Bool, Bi.UBit(U32.shr(x), k), Bi.UBit(x, 1n+k), Bt.ubit_shr(x, k)), Bt.or_bit_l(U32.shrn(x, 1n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 1n))), k, h))

def down_fill1(+x: U32, +k: Nat, hF: {Bi.UBit(U32.not(U32.shrn(2147483647, 1n)), k) == True{} : Bool}, h: {Bi.UBit(Fv.down(x, 1n), k) == False{} : Bool}) -> {Bi.UBit(x, 31n) == False{} : Bool}:
  Bt.fill(x, k, U32.not(U32.shrn(2147483647, 1n)), U32.is_zero(U32.and(x, 2147483648)), {==}, hF, Bt.or_bit_r(U32.shrn(x, 1n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 1n))), k, h))

def down_shr2(+x: U32, +k: Nat, h: {Bi.UBit(Fv.down(x, 2n), k) == False{} : Bool}) -> {Bi.UBit(x, 2n+k) == False{} : Bool}:
  Equal.trans(Bool, Bi.UBit(x, 2n+k), Bi.UBit(U32.shr(U32.shr(x)), k), False{}, Equal.sym(Bool, Bi.UBit(U32.shr(U32.shr(x)), k), Bi.UBit(x, 2n+k), Equal.trans(Bool, Bi.UBit(U32.shr(U32.shr(x)), k), Bi.UBit(U32.shr(x), 1n+k), Bi.UBit(x, 2n+k), Bt.ubit_shr(U32.shr(x), k), Bt.ubit_shr(x, 1n+k))), Bt.or_bit_l(U32.shrn(x, 2n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 2n))), k, h))

def down_fill2(+x: U32, +k: Nat, hF: {Bi.UBit(U32.not(U32.shrn(2147483647, 2n)), k) == True{} : Bool}, h: {Bi.UBit(Fv.down(x, 2n), k) == False{} : Bool}) -> {Bi.UBit(x, 31n) == False{} : Bool}:
  Bt.fill(x, k, U32.not(U32.shrn(2147483647, 2n)), U32.is_zero(U32.and(x, 2147483648)), {==}, hF, Bt.or_bit_r(U32.shrn(x, 2n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 2n))), k, h))

# under one binder, and under two
def down1(+x: U32, +j: Nat, h: {Bi.UBit(Fv.down(x, 1n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(1n+j, 31n)) == False{} : Bool}:
  match j:
    case 0n:
      down_shr1(x, 0n, h)
    case 1n++j:
      match j:
        case 0n:
          down_shr1(x, 1n, h)
        case 1n++j:
          match j:
            case 0n:
              down_shr1(x, 2n, h)
            case 1n++j:
              match j:
                case 0n:
                  down_shr1(x, 3n, h)
                case 1n++j:
                  match j:
                    case 0n:
                      down_shr1(x, 4n, h)
                    case 1n++j:
                      match j:
                        case 0n:
                          down_shr1(x, 5n, h)
                        case 1n++j:
                          match j:
                            case 0n:
                              down_shr1(x, 6n, h)
                            case 1n++j:
                              match j:
                                case 0n:
                                  down_shr1(x, 7n, h)
                                case 1n++j:
                                  match j:
                                    case 0n:
                                      down_shr1(x, 8n, h)
                                    case 1n++j:
                                      match j:
                                        case 0n:
                                          down_shr1(x, 9n, h)
                                        case 1n++j:
                                          match j:
                                            case 0n:
                                              down_shr1(x, 10n, h)
                                            case 1n++j:
                                              match j:
                                                case 0n:
                                                  down_shr1(x, 11n, h)
                                                case 1n++j:
                                                  match j:
                                                    case 0n:
                                                      down_shr1(x, 12n, h)
                                                    case 1n++j:
                                                      match j:
                                                        case 0n:
                                                          down_shr1(x, 13n, h)
                                                        case 1n++j:
                                                          match j:
                                                            case 0n:
                                                              down_shr1(x, 14n, h)
                                                            case 1n++j:
                                                              match j:
                                                                case 0n:
                                                                  down_shr1(x, 15n, h)
                                                                case 1n++j:
                                                                  match j:
                                                                    case 0n:
                                                                      down_shr1(x, 16n, h)
                                                                    case 1n++j:
                                                                      match j:
                                                                        case 0n:
                                                                          down_shr1(x, 17n, h)
                                                                        case 1n++j:
                                                                          match j:
                                                                            case 0n:
                                                                              down_shr1(x, 18n, h)
                                                                            case 1n++j:
                                                                              match j:
                                                                                case 0n:
                                                                                  down_shr1(x, 19n, h)
                                                                                case 1n++j:
                                                                                  match j:
                                                                                    case 0n:
                                                                                      down_shr1(x, 20n, h)
                                                                                    case 1n++j:
                                                                                      match j:
                                                                                        case 0n:
                                                                                          down_shr1(x, 21n, h)
                                                                                        case 1n++j:
                                                                                          match j:
                                                                                            case 0n:
                                                                                              down_shr1(x, 22n, h)
                                                                                            case 1n++j:
                                                                                              match j:
                                                                                                case 0n:
                                                                                                  down_shr1(x, 23n, h)
                                                                                                case 1n++j:
                                                                                                  match j:
                                                                                                    case 0n:
                                                                                                      down_shr1(x, 24n, h)
                                                                                                    case 1n++j:
                                                                                                      match j:
                                                                                                        case 0n:
                                                                                                          down_shr1(x, 25n, h)
                                                                                                        case 1n++j:
                                                                                                          match j:
                                                                                                            case 0n:
                                                                                                              down_shr1(x, 26n, h)
                                                                                                            case 1n++j:
                                                                                                              match j:
                                                                                                                case 0n:
                                                                                                                  down_shr1(x, 27n, h)
                                                                                                                case 1n++j:
                                                                                                                  match j:
                                                                                                                    case 0n:
                                                                                                                      down_shr1(x, 28n, h)
                                                                                                                    case 1n++j:
                                                                                                                      match j:
                                                                                                                        case 0n:
                                                                                                                          down_shr1(x, 29n, h)
                                                                                                                        case 1n++j:
                                                                                                                          match j:
                                                                                                                            case 0n:
                                                                                                                              down_shr1(x, 30n, h)
                                                                                                                            case 1n++j:
                                                                                                                              match j:
                                                                                                                                case 0n:
                                                                                                                                  down_fill1(x, 31n, {==}, h)
                                                                                                                                case 1n++j:
                                                                                                                                  down_fill1(x, 31n, {==}, h)

def down2(+x: U32, +j: Nat, h: {Bi.UBit(Fv.down(x, 2n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(2n+j, 31n)) == False{} : Bool}:
  match j:
    case 0n:
      down_shr2(x, 0n, h)
    case 1n++j:
      match j:
        case 0n:
          down_shr2(x, 1n, h)
        case 1n++j:
          match j:
            case 0n:
              down_shr2(x, 2n, h)
            case 1n++j:
              match j:
                case 0n:
                  down_shr2(x, 3n, h)
                case 1n++j:
                  match j:
                    case 0n:
                      down_shr2(x, 4n, h)
                    case 1n++j:
                      match j:
                        case 0n:
                          down_shr2(x, 5n, h)
                        case 1n++j:
                          match j:
                            case 0n:
                              down_shr2(x, 6n, h)
                            case 1n++j:
                              match j:
                                case 0n:
                                  down_shr2(x, 7n, h)
                                case 1n++j:
                                  match j:
                                    case 0n:
                                      down_shr2(x, 8n, h)
                                    case 1n++j:
                                      match j:
                                        case 0n:
                                          down_shr2(x, 9n, h)
                                        case 1n++j:
                                          match j:
                                            case 0n:
                                              down_shr2(x, 10n, h)
                                            case 1n++j:
                                              match j:
                                                case 0n:
                                                  down_shr2(x, 11n, h)
                                                case 1n++j:
                                                  match j:
                                                    case 0n:
                                                      down_shr2(x, 12n, h)
                                                    case 1n++j:
                                                      match j:
                                                        case 0n:
                                                          down_shr2(x, 13n, h)
                                                        case 1n++j:
                                                          match j:
                                                            case 0n:
                                                              down_shr2(x, 14n, h)
                                                            case 1n++j:
                                                              match j:
                                                                case 0n:
                                                                  down_shr2(x, 15n, h)
                                                                case 1n++j:
                                                                  match j:
                                                                    case 0n:
                                                                      down_shr2(x, 16n, h)
                                                                    case 1n++j:
                                                                      match j:
                                                                        case 0n:
                                                                          down_shr2(x, 17n, h)
                                                                        case 1n++j:
                                                                          match j:
                                                                            case 0n:
                                                                              down_shr2(x, 18n, h)
                                                                            case 1n++j:
                                                                              match j:
                                                                                case 0n:
                                                                                  down_shr2(x, 19n, h)
                                                                                case 1n++j:
                                                                                  match j:
                                                                                    case 0n:
                                                                                      down_shr2(x, 20n, h)
                                                                                    case 1n++j:
                                                                                      match j:
                                                                                        case 0n:
                                                                                          down_shr2(x, 21n, h)
                                                                                        case 1n++j:
                                                                                          match j:
                                                                                            case 0n:
                                                                                              down_shr2(x, 22n, h)
                                                                                            case 1n++j:
                                                                                              match j:
                                                                                                case 0n:
                                                                                                  down_shr2(x, 23n, h)
                                                                                                case 1n++j:
                                                                                                  match j:
                                                                                                    case 0n:
                                                                                                      down_shr2(x, 24n, h)
                                                                                                    case 1n++j:
                                                                                                      match j:
                                                                                                        case 0n:
                                                                                                          down_shr2(x, 25n, h)
                                                                                                        case 1n++j:
                                                                                                          match j:
                                                                                                            case 0n:
                                                                                                              down_shr2(x, 26n, h)
                                                                                                            case 1n++j:
                                                                                                              match j:
                                                                                                                case 0n:
                                                                                                                  down_shr2(x, 27n, h)
                                                                                                                case 1n++j:
                                                                                                                  match j:
                                                                                                                    case 0n:
                                                                                                                      down_shr2(x, 28n, h)
                                                                                                                    case 1n++j:
                                                                                                                      match j:
                                                                                                                        case 0n:
                                                                                                                          down_shr2(x, 29n, h)
                                                                                                                        case 1n++j:
                                                                                                                          match j:
                                                                                                                            case 0n:
                                                                                                                              down_fill2(x, 30n, {==}, h)
                                                                                                                            case 1n++j:
                                                                                                                              match j:
                                                                                                                                case 0n:
                                                                                                                                  down_fill2(x, 31n, {==}, h)
                                                                                                                                case 1n++j:
                                                                                                                                  down_fill2(x, 31n, {==}, h)

# a clear bit below 31
def clear_min(+x: U32, +i: Nat, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(x, i) == True{} : Bool}) -> {Bi.UBit(x, Nat.min(i, 31n)) == False{} : Bool}:
  match i:
    case 0n:
      Bt.clear_at(x, U32.shln(1, 0n), 0n, {==}, b)
    case 1n++i:
      match i:
        case 0n:
          Bt.clear_at(x, U32.shln(1, 1n), 1n, {==}, b)
        case 1n++i:
          match i:
            case 0n:
              Bt.clear_at(x, U32.shln(1, 2n), 2n, {==}, b)
            case 1n++i:
              match i:
                case 0n:
                  Bt.clear_at(x, U32.shln(1, 3n), 3n, {==}, b)
                case 1n++i:
                  match i:
                    case 0n:
                      Bt.clear_at(x, U32.shln(1, 4n), 4n, {==}, b)
                    case 1n++i:
                      match i:
                        case 0n:
                          Bt.clear_at(x, U32.shln(1, 5n), 5n, {==}, b)
                        case 1n++i:
                          match i:
                            case 0n:
                              Bt.clear_at(x, U32.shln(1, 6n), 6n, {==}, b)
                            case 1n++i:
                              match i:
                                case 0n:
                                  Bt.clear_at(x, U32.shln(1, 7n), 7n, {==}, b)
                                case 1n++i:
                                  match i:
                                    case 0n:
                                      Bt.clear_at(x, U32.shln(1, 8n), 8n, {==}, b)
                                    case 1n++i:
                                      match i:
                                        case 0n:
                                          Bt.clear_at(x, U32.shln(1, 9n), 9n, {==}, b)
                                        case 1n++i:
                                          match i:
                                            case 0n:
                                              Bt.clear_at(x, U32.shln(1, 10n), 10n, {==}, b)
                                            case 1n++i:
                                              match i:
                                                case 0n:
                                                  Bt.clear_at(x, U32.shln(1, 11n), 11n, {==}, b)
                                                case 1n++i:
                                                  match i:
                                                    case 0n:
                                                      Bt.clear_at(x, U32.shln(1, 12n), 12n, {==}, b)
                                                    case 1n++i:
                                                      match i:
                                                        case 0n:
                                                          Bt.clear_at(x, U32.shln(1, 13n), 13n, {==}, b)
                                                        case 1n++i:
                                                          match i:
                                                            case 0n:
                                                              Bt.clear_at(x, U32.shln(1, 14n), 14n, {==}, b)
                                                            case 1n++i:
                                                              match i:
                                                                case 0n:
                                                                  Bt.clear_at(x, U32.shln(1, 15n), 15n, {==}, b)
                                                                case 1n++i:
                                                                  match i:
                                                                    case 0n:
                                                                      Bt.clear_at(x, U32.shln(1, 16n), 16n, {==}, b)
                                                                    case 1n++i:
                                                                      match i:
                                                                        case 0n:
                                                                          Bt.clear_at(x, U32.shln(1, 17n), 17n, {==}, b)
                                                                        case 1n++i:
                                                                          match i:
                                                                            case 0n:
                                                                              Bt.clear_at(x, U32.shln(1, 18n), 18n, {==}, b)
                                                                            case 1n++i:
                                                                              match i:
                                                                                case 0n:
                                                                                  Bt.clear_at(x, U32.shln(1, 19n), 19n, {==}, b)
                                                                                case 1n++i:
                                                                                  match i:
                                                                                    case 0n:
                                                                                      Bt.clear_at(x, U32.shln(1, 20n), 20n, {==}, b)
                                                                                    case 1n++i:
                                                                                      match i:
                                                                                        case 0n:
                                                                                          Bt.clear_at(x, U32.shln(1, 21n), 21n, {==}, b)
                                                                                        case 1n++i:
                                                                                          match i:
                                                                                            case 0n:
                                                                                              Bt.clear_at(x, U32.shln(1, 22n), 22n, {==}, b)
                                                                                            case 1n++i:
                                                                                              match i:
                                                                                                case 0n:
                                                                                                  Bt.clear_at(x, U32.shln(1, 23n), 23n, {==}, b)
                                                                                                case 1n++i:
                                                                                                  match i:
                                                                                                    case 0n:
                                                                                                      Bt.clear_at(x, U32.shln(1, 24n), 24n, {==}, b)
                                                                                                    case 1n++i:
                                                                                                      match i:
                                                                                                        case 0n:
                                                                                                          Bt.clear_at(x, U32.shln(1, 25n), 25n, {==}, b)
                                                                                                        case 1n++i:
                                                                                                          match i:
                                                                                                            case 0n:
                                                                                                              Bt.clear_at(x, U32.shln(1, 26n), 26n, {==}, b)
                                                                                                            case 1n++i:
                                                                                                              match i:
                                                                                                                case 0n:
                                                                                                                  Bt.clear_at(x, U32.shln(1, 27n), 27n, {==}, b)
                                                                                                                case 1n++i:
                                                                                                                  match i:
                                                                                                                    case 0n:
                                                                                                                      Bt.clear_at(x, U32.shln(1, 28n), 28n, {==}, b)
                                                                                                                    case 1n++i:
                                                                                                                      match i:
                                                                                                                        case 0n:
                                                                                                                          Bt.clear_at(x, U32.shln(1, 29n), 29n, {==}, b)
                                                                                                                        case 1n++i:
                                                                                                                          match i:
                                                                                                                            case 0n:
                                                                                                                              Bt.clear_at(x, U32.shln(1, 30n), 30n, {==}, b)
                                                                                                                            case 1n++i:
                                                                                                                              match i:
                                                                                                                                case 0n:
                                                                                                                                  K.ff({Bi.UBit(x, 31n) == False{} : Bool}, h)
                                                                                                                                case 1n++i:
                                                                                                                                  K.ff({Bi.UBit(x, 31n) == False{} : Bool}, h)

def lacks_var(+v: Nat, +j: Nat, c: Bool, e: {Nat.is_eq(v, j) == c : Bool}, h: {Bi.UBit(Fv.bit(v), Nat.min(j, 31n)) == False{} : Bool}) -> {Bool.not(c) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, False{}, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), True{}, Equal.sym(Bool, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), False{}, h), Equal.trans(Bool, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), Bi.UBit(Fv.bit(j), Nat.min(j, 31n)), True{}, Equal.cong(Nat, Bool, u => Bi.UBit(Fv.bit(u), Nat.min(j, 31n)), v, j, K.eq.nat(v, j, e)), lacks_bit(j)))

def lacks_at(T: Bk.Term, +j: Nat, +h: {Bi.UBit(Term.fv(T), Nat.min(j, 31n)) == False{} : Bool}) -> {Mg.Term.lacks(T, j) == True{} : Bool}:
  match T:
    case Bk.Term.Var{+v}:
      lacks_var(v, j, Nat.is_eq(v, j), {==}, h)
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Let{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Typ{+a}:
      lacks_at(a, j, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.All{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Lam{+q, +a}:
      lacks_at(a, 1n+j, down1(Term.fv(a), j, h))
    case Bk.Term.App{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Sig{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Prj{+a}:
      lacks_at(a, j, h)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, j), Bool.and(Mg.Term.lacks(b, j), Mg.Term.lacks(x, j)), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h)), K.and.i(Mg.Term.lacks(b, j), Mg.Term.lacks(x, j), lacks_at(b, j, Bt.or_bit_l(Term.fv(b), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h))), lacks_at(x, j, Bt.or_bit_r(Term.fv(b), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, j), Bool.and(Mg.Term.lacks(b, 2n+j), Mg.Term.lacks(x, j)), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)), K.and.i(Mg.Term.lacks(b, 2n+j), Mg.Term.lacks(x, j), lacks_at(b, 2n+j, down2(Term.fv(b), j, Bt.or_bit_l(Fv.down(Term.fv(b), 2n), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)))), lacks_at(x, j, Bt.or_bit_r(Fv.down(Term.fv(b), 2n), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)))))

# L2: a clear bit below 31 says that the index is not in the term
def fv_lacks(T: Bk.Term, +i: Nat, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(Term.fv(T), i) == True{} : Bool}) -> {Mg.Term.lacks(T, i) == True{} : Bool}:
  match T:
    case Bk.Term.Var{+v}:
      lacks_at(Bk.Term.Var{v}, i, clear_min(Term.fv(Bk.Term.Var{v}), i, h, b))
    case Bk.Term.Ref{+k}:
      lacks_at(Bk.Term.Ref{k}, i, clear_min(Term.fv(Bk.Term.Ref{k}), i, h, b))
    case Bk.Term.Ann{+a, +c}:
      lacks_at(Bk.Term.Ann{a, c}, i, clear_min(Term.fv(Bk.Term.Ann{a, c}), i, h, b))
    case Bk.Term.Let{+q, +a, +c}:
      lacks_at(Bk.Term.Let{q, a, c}, i, clear_min(Term.fv(Bk.Term.Let{q, a, c}), i, h, b))
    case Bk.Term.Typ{+a}:
      lacks_at(Bk.Term.Typ{a}, i, clear_min(Term.fv(Bk.Term.Typ{a}), i, h, b))
    case Bk.Term.Min{+a, +c}:
      lacks_at(Bk.Term.Min{a, c}, i, clear_min(Term.fv(Bk.Term.Min{a, c}), i, h, b))
    case Bk.Term.All{+q, +a, +c}:
      lacks_at(Bk.Term.All{q, a, c}, i, clear_min(Term.fv(Bk.Term.All{q, a, c}), i, h, b))
    case Bk.Term.Lam{+q, +a}:
      lacks_at(Bk.Term.Lam{q, a}, i, clear_min(Term.fv(Bk.Term.Lam{q, a}), i, h, b))
    case Bk.Term.App{+q, +a, +c}:
      lacks_at(Bk.Term.App{q, a, c}, i, clear_min(Term.fv(Bk.Term.App{q, a, c}), i, h, b))
    case Bk.Term.Sig{+q, +a, +c}:
      lacks_at(Bk.Term.Sig{q, a, c}, i, clear_min(Term.fv(Bk.Term.Sig{q, a, c}), i, h, b))
    case Bk.Term.Tup{+q, +a, +c}:
      lacks_at(Bk.Term.Tup{q, a, c}, i, clear_min(Term.fv(Bk.Term.Tup{q, a, c}), i, h, b))
    case Bk.Term.Prj{+a}:
      lacks_at(Bk.Term.Prj{a}, i, clear_min(Term.fv(Bk.Term.Prj{a}), i, h, b))
    case Bk.Term.Enu{+ks}:
      lacks_at(Bk.Term.Enu{ks}, i, clear_min(Term.fv(Bk.Term.Enu{ks}), i, h, b))
    case Bk.Term.Lab{+k}:
      lacks_at(Bk.Term.Lab{k}, i, clear_min(Term.fv(Bk.Term.Lab{k}), i, h, b))
    case Bk.Term.Mat{+k, +a, +c}:
      lacks_at(Bk.Term.Mat{k, a, c}, i, clear_min(Term.fv(Bk.Term.Mat{k, a, c}), i, h, b))
    case Bk.Term.Efq{}:
      lacks_at(Bk.Term.Efq{}, i, clear_min(Term.fv(Bk.Term.Efq{}), i, h, b))
    case Bk.Term.Eql{+a, +c, +x}:
      lacks_at(Bk.Term.Eql{a, c, x}, i, clear_min(Term.fv(Bk.Term.Eql{a, c, x}), i, h, b))
    case Bk.Term.Rfl{}:
      lacks_at(Bk.Term.Rfl{}, i, clear_min(Term.fv(Bk.Term.Rfl{}), i, h, b))
    case Bk.Term.Rwt{+a, +c, +x}:
      lacks_at(Bk.Term.Rwt{a, c, x}, i, clear_min(Term.fv(Bk.Term.Rwt{a, c, x}), i, h, b))
