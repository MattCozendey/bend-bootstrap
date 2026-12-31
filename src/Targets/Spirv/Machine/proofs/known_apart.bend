# Two ranges of words that are apart, as known.bend asks for them
# ================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nu
import ./passes_count.bend as Pc
import ./park_pass.bend as Pp
import ./known.bend as Kn

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def differ(x: Nat, y: Nat, h: Li.Le(1n+x, y)) -> {Nat.is_eq(y, x) == False{} : Bool}:
  match x y h:
    case 0n 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+p 0n h:
      K.ff({Nat.is_eq(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q h:
      differ(p, q, h)

def fits.less(+a: Nat, +b: Nat, +f: Pc.Fits(b), h: Li.Le(a, b)) -> Pc.Fits(a):
  N.fits.le(Nu.n32(), a, b, h, f)

def sum(+p: Nat, +d: Nat) -> {U32.add(U32.add(Gr.U(p), 0), U32.from_nat(d)) == Gr.U(Nat.add(p, d)) : U32}:
  %Equal.sym(U32, U32.from_nat(d), Gr.U(d), N.u32.from(d)) : {U32.add(U32.add(Gr.U(p), 0), _) == Gr.U(Nat.add(p, d)) : U32}
  Gr.eq([p, d], [], Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==})

def row(k: Nat, +p: Nat, +q: Nat, +n: Nat, +d: Nat, +hd: Li.Le(1n+d, n), +h: Li.Le(Nat.add(p, n), q), +f: Pc.Fits(Nat.add(q, k))) -> Yes(Kn.Apart.row(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), U32.from_nat(d), k)):
  match k:
    case 0n:
      {==}
    case 1n+(+e):
      +x = Nat.add(p, d)
      +y = Nat.add(q, e)
      +fy = fits.less(y, Nat.add(q, 1n+e), f, Li.le([q, e], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}))
      +l = {Li.le([p, d, n, q, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, (hd, (h, Unit{})), {==}) : Li.Le(1n+x, y)}
      %Equal.sym(U32, U32.add(U32.add(Gr.U(q), 0), U32.from_nat(e)), Gr.U(y), sum(q, e)) : Yes(Bool.and(Bool.not(U32.is_eq(_, U32.add(U32.add(Gr.U(p), 0), U32.from_nat(d)))), Kn.Apart.row(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), U32.from_nat(d), e)))
      %Equal.sym(U32, U32.add(U32.add(Gr.U(p), 0), U32.from_nat(d)), Gr.U(x), sum(p, d)) : Yes(Bool.and(Bool.not(U32.is_eq(Gr.U(y), _)), Kn.Apart.row(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), U32.from_nat(d), e)))
      %Equal.sym(Bool, U32.is_eq(Gr.U(y), Gr.U(x)), False{}, Pp.other.word(y, x, fy, fits.less(x, y, fy, Li.le([x, y], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (l, Unit{}), {==})), differ(x, y, l))) :
        Yes(Bool.and(Bool.not(_), Kn.Apart.row(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), U32.from_nat(d), e)))
      row(e, p, q, n, d, hd, h, fy)

def rows(m: Nat, +k: Nat, +p: Nat, +q: Nat, +n: Nat, +hm: Li.Le(m, n), +h: Li.Le(Nat.add(p, n), q), +f: Pc.Fits(Nat.add(q, k))) -> Yes(Kn.Apart.all(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), m, k)):
  match m:
    case 0n:
      {==}
    case 1n+(+d):
      %Equal.sym(Bool, Kn.Apart.row(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), U32.from_nat(d), k), True{}, row(k, p, q, n, d, hm, h, f)) : Yes(Bool.and(_, Kn.Apart.all(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), d, k)))
      rows(d, k, p, q, n, Li.le([d, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hm, Unit{}), {==}), h, f)

# LEMMA: n words from p on end before the k words from q on
def apart(+n: Nat, +k: Nat, +p: Nat, +q: Nat, +h: Li.Le(Nat.add(p, n), q), +f: Pc.Fits(Nat.add(q, k))) -> Yes(Kn.Apart.all(U32.add(Gr.U(p), 0), U32.add(Gr.U(q), 0), n, k)):
  rows(n, k, p, q, n, Li.le([n], Nil{}, Li.E.v{0n}, Li.E.v{0n}, Unit{}, {==}), h, f)
