# Drive: templates that compare equal are equal
# =============================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./val_num.bend as N
import ./name_eq.bend as Q
import ./run_spec.bend as W
import ../../Code/proofs/view.bend as Vc
import ./view_dr.bend as Vd

# Helpers
# -------

def all2(p1: Bool, -p2: Unit -> Bool, -G: Type, h: R.True(Dr.Bool.all(p1, p2)),
  k: R.True(p1) -> R.True(p2(Unit{})) -> G) -> G:
  match p1:
    case True{}:
      k({==}, h)
    case False{}:
      K.ff(G, h)

def all3(p1: Bool, p2: Bool, -p3: Unit -> Bool, -G: Type,
  h: R.True(Dr.Bool.all(p1, u => Dr.Bool.all(p2, p3))),
  k: R.True(p1) -> R.True(p2) -> R.True(p3(Unit{})) -> G) -> G:
  all2(p1, u => Dr.Bool.all(p2, p3), G, h, h1 => h23 => all2(p2, p3, G, h23, h2 => h3 => k(h1, h2, h3)))

def all4(p1: Bool, p2: Bool, p3: Bool, -p4: Unit -> Bool, -G: Type,
  h: R.True(Dr.Bool.all(p1, u => Dr.Bool.all(p2, u => Dr.Bool.all(p3, p4)))),
  k: R.True(p1) -> R.True(p2) -> R.True(p3) -> R.True(p4(Unit{})) -> G) -> G:
  all2(p1, u => Dr.Bool.all(p2, u => Dr.Bool.all(p3, p4)), G, h,
    h1 => h234 => all3(p2, p3, p4, G, h234, h2 => h3 => h4 => k(h1, h2, h3, h4)))

def all5(p1: Bool, p2: Bool, p3: Bool, p4: Bool, -p5: Unit -> Bool, -G: Type,
  h: R.True(Dr.Bool.all(p1, u => Dr.Bool.all(p2, u => Dr.Bool.all(p3, u => Dr.Bool.all(p4, p5))))),
  k: R.True(p1) -> R.True(p2) -> R.True(p3) -> R.True(p4) -> R.True(p5(Unit{})) -> G) -> G:
  all2(p1, u => Dr.Bool.all(p2, u => Dr.Bool.all(p3, u => Dr.Bool.all(p4, p5))), G, h,
    h1 => h2345 => all4(p2, p3, p4, p5, G, h2345, h2 => h3 => h4 => h5 => k(h1, h2, h3, h4, h5)))

def eq1(-A: Type, -R0: Type, -f: A -> R0, -x1: A, -y1: A, e1: {x1 == y1 : A}) -> {f(x1) == f(y1) : R0}:
  %e1 : {f(x1) == f(_) : R0}
  {==}

def eq2(-A: Type, -B: Type, -R0: Type, -f: A -> B -> R0, -x1: A, -y1: A, -x2: B, -y2: B,
  e1: {x1 == y1 : A}, e2: {x2 == y2 : B}) -> {f(x1, x2) == f(y1, y2) : R0}:
  %e1 : {f(x1, x2) == f(_, y2) : R0}
  %e2 : {f(x1, x2) == f(x1, _) : R0}
  {==}

def eq3(-A: Type, -B: Type, -C: Type, -R0: Type, -f: A -> B -> C -> R0,
  -x1: A, -y1: A, -x2: B, -y2: B, -x3: C, -y3: C,
  e1: {x1 == y1 : A}, e2: {x2 == y2 : B}, e3: {x3 == y3 : C}) -> {f(x1, x2, x3) == f(y1, y2, y3) : R0}:
  %e1 : {f(x1, x2, x3) == f(_, y2, y3) : R0}
  %e2 : {f(x1, x2, x3) == f(x1, _, y3) : R0}
  %e3 : {f(x1, x2, x3) == f(x1, x2, _) : R0}
  {==}

def eq4(-A: Type, -B: Type, -C: Type, -D: Type, -R0: Type, -f: A -> B -> C -> D -> R0,
  -x1: A, -y1: A, -x2: B, -y2: B, -x3: C, -y3: C, -x4: D, -y4: D,
  e1: {x1 == y1 : A}, e2: {x2 == y2 : B}, e3: {x3 == y3 : C}, e4: {x4 == y4 : D}) -> {f(x1, x2, x3, x4) == f(y1, y2, y3, y4) : R0}:
  %e1 : {f(x1, x2, x3, x4) == f(_, y2, y3, y4) : R0}
  %e2 : {f(x1, x2, x3, x4) == f(x1, _, y3, y4) : R0}
  %e3 : {f(x1, x2, x3, x4) == f(x1, x2, _, y4) : R0}
  %e4 : {f(x1, x2, x3, x4) == f(x1, x2, x3, _) : R0}
  {==}

def eq5(-A: Type, -B: Type, -C: Type, -D: Type, -E: Type, -R0: Type, -f: A -> B -> C -> D -> E -> R0,
  -x1: A, -y1: A, -x2: B, -y2: B, -x3: C, -y3: C, -x4: D, -y4: D, -x5: E, -y5: E,
  e1: {x1 == y1 : A}, e2: {x2 == y2 : B}, e3: {x3 == y3 : C}, e4: {x4 == y4 : D}, e5: {x5 == y5 : E}) -> {f(x1, x2, x3, x4, x5) == f(y1, y2, y3, y4, y5) : R0}:
  %e1 : {f(x1, x2, x3, x4, x5) == f(_, y2, y3, y4, y5) : R0}
  %e2 : {f(x1, x2, x3, x4, x5) == f(x1, _, y3, y4, y5) : R0}
  %e3 : {f(x1, x2, x3, x4, x5) == f(x1, x2, _, y4, y5) : R0}
  %e4 : {f(x1, x2, x3, x4, x5) == f(x1, x2, x3, _, y5) : R0}
  %e5 : {f(x1, x2, x3, x4, x5) == f(x1, x2, x3, x4, _) : R0}
  {==}

# Small types
# -----------

def bool.eq(a: Bool, b: Bool, h: R.True(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      h
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, h)
    case True{} True{}:
      {==}

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: R.True(Nt.Quan.is_eq(a, b))) -> {a == b : Bk.Quan}:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def mark.eq(a: Dr.Mark, b: Dr.Mark, h: R.True(Dr.Mark.is_eq(a, b))) -> {a == b : Dr.Mark}:
  match a b:
    case Dr.Mark.one{} Dr.Mark.one{}: {==}
    case Dr.Mark.one{} Dr.Mark.some{}: K.ff({Dr.Mark.one{} == Dr.Mark.some{} : Dr.Mark}, h)
    case Dr.Mark.one{} Dr.Mark.two{}: K.ff({Dr.Mark.one{} == Dr.Mark.two{} : Dr.Mark}, h)
    case Dr.Mark.some{} Dr.Mark.one{}: K.ff({Dr.Mark.some{} == Dr.Mark.one{} : Dr.Mark}, h)
    case Dr.Mark.some{} Dr.Mark.some{}: {==}
    case Dr.Mark.some{} Dr.Mark.two{}: K.ff({Dr.Mark.some{} == Dr.Mark.two{} : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.one{}: K.ff({Dr.Mark.two{} == Dr.Mark.one{} : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.some{}: K.ff({Dr.Mark.two{} == Dr.Mark.some{} : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.two{}: {==}

def way.eq(a: Fl.Way, b: Fl.Way, h: R.True(Fl.Way.is_eq(a, b))) -> {a == b : Fl.Way}:
  match a b:
    case Fl.Way.run{} Fl.Way.run{}: {==}
    case Fl.Way.run{} Fl.Way.fun{d}: K.ff({Fl.Way.run{} == Fl.Way.fun{d} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.exp{}: K.ff({Fl.Way.run{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.frame{}: K.ff({Fl.Way.run{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.fun{d} Fl.Way.run{}: K.ff({Fl.Way.fun{d} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.fun{+d} Fl.Way.fun{+e}: eq1(Bool, Fl.Way, x => Fl.Way.fun{x}, d, e, bool.eq(d, e, h))
    case Fl.Way.fun{d} Fl.Way.exp{}: K.ff({Fl.Way.fun{d} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.fun{d} Fl.Way.frame{}: K.ff({Fl.Way.fun{d} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.run{}: K.ff({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.fun{d}: K.ff({Fl.Way.exp{} == Fl.Way.fun{d} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.exp{}: {==}
    case Fl.Way.exp{} Fl.Way.frame{}: K.ff({Fl.Way.exp{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.run{}: K.ff({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.fun{d}: K.ff({Fl.Way.frame{} == Fl.Way.fun{d} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.exp{}: K.ff({Fl.Way.frame{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.frame{}: {==}

def sort.eq(a: Dr.Sort, b: Dr.Sort, +h: R.True(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  match a b:
    case Dr.Sort.any{} Dr.Sort.any{}: {==}
    case Dr.Sort.any{} Dr.Sort.free{}: K.ff({Dr.Sort.any{} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.data{}: K.ff({Dr.Sort.any{} == Dr.Sort.data{} : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.num{+yt}: K.ff({Dr.Sort.any{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.any{}: K.ff({Dr.Sort.free{} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.free{}: {==}
    case Dr.Sort.free{} Dr.Sort.data{}: K.ff({Dr.Sort.free{} == Dr.Sort.data{} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.num{+yt}: K.ff({Dr.Sort.free{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.any{}: K.ff({Dr.Sort.data{} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.free{}: K.ff({Dr.Sort.data{} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.data{}: {==}
    case Dr.Sort.data{} Dr.Sort.num{+yt}: K.ff({Dr.Sort.data{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.num{+xt} Dr.Sort.any{}: K.ff({Dr.Sort.num{xt} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.num{+xt} Dr.Sort.free{}: K.ff({Dr.Sort.num{xt} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.num{+xt} Dr.Sort.data{}: K.ff({Dr.Sort.num{xt} == Dr.Sort.data{} : Dr.Sort}, h)
    case Dr.Sort.num{+xt} Dr.Sort.num{+yt}: eq1(Nt.Num, Dr.Sort, z => Dr.Sort.num{z}, xt, yt, N.num.eq(xt, yt, h))

def up.eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, h: R.True(Dr.Nat.maybe_eq(a, b))) -> {a == b : Maybe<&2, Nat>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{y}: K.ff({None{} == Some{y} : Maybe<&2, Nat>}, h)
    case Some{x} None{}: K.ff({Some{x} == None{} : Maybe<&2, Nat>}, h)
    case Some{+x} Some{+y}: eq1(Nat, Maybe<&2, Nat>, z => Some{z}, x, y, Sk.eq.nat(x, y, h))

def at.eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>, +h: R.True(Dr.Atom.at_eq(a, b))) -> {a == b : Maybe<&2, Fl.Atom>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{Fl.Atom.loc{+y}}: K.ff({None{} == Some{Fl.Atom.loc{y}} : Maybe<&2, Fl.Atom>}, h)
    case None{} Some{Fl.Atom.imm{+y}}: K.ff({None{} == Some{Fl.Atom.imm{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} None{}: K.ff({Some{Fl.Atom.loc{x}} == None{} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.loc{+y}}: eq1(Nat, Maybe<&2, Fl.Atom>, z => Some{Fl.Atom.loc{z}}, x, y, N.eq.nat(x, y, h))
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.imm{+y}}: K.ff({Some{Fl.Atom.loc{x}} == Some{Fl.Atom.imm{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} None{}: K.ff({Some{Fl.Atom.imm{x}} == None{} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.loc{+y}}: K.ff({Some{Fl.Atom.imm{x}} == Some{Fl.Atom.loc{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.imm{+y}}: eq1(Fl.Val, Maybe<&2, Fl.Atom>, z => Some{Fl.Atom.imm{z}}, x, y, Q.val.eq(x, y, h))

# Codes
# -----

def atom.eq(a: Cd.Atom, b: Cd.Atom, +h: R.True(Dr.Atom.is_eq(a, b))) -> {a == b : Cd.Atom}:
  match a:
    case Cd.Atom.loc{+xi}:
      Vc.atom.at(0n, b, b0 => Dr.Atom.is_eq(Cd.Atom.loc{xi}, b0), b0 => {Cd.Atom.loc{xi} == b0 : Cd.Atom}, h, {==},
        yi => h0 => eq1(Nat, Cd.Atom, z => Cd.Atom.loc{z}, xi, yi, N.eq.nat(xi, yi, h0)))
    case Cd.Atom.lab{+xk}:
      Vc.atom.at(1n, b, b0 => Dr.Atom.is_eq(Cd.Atom.lab{xk}, b0), b0 => {Cd.Atom.lab{xk} == b0 : Cd.Atom}, h, {==},
        yk => h0 => eq1(List<&2, Word(8n)>, Cd.Atom, z => Cd.Atom.lab{z}, xk, yk, K.same.eq(xk, yk, h0)))
    case Cd.Atom.rfl{}:
      Vc.atom.at(2n, b, b0 => Dr.Atom.is_eq(Cd.Atom.rfl{}, b0), b0 => {Cd.Atom.rfl{} == b0 : Cd.Atom}, h, {==}, h0 => {==})
    case Cd.Atom.opq{}:
      Vc.atom.at(3n, b, b0 => Dr.Atom.is_eq(Cd.Atom.opq{}, b0), b0 => {Cd.Atom.opq{} == b0 : Cd.Atom}, h, {==}, h0 => {==})
    case Cd.Atom.nil{}:
      Vc.atom.at(4n, b, b0 => Dr.Atom.is_eq(Cd.Atom.nil{}, b0), b0 => {Cd.Atom.nil{} == b0 : Cd.Atom}, h, {==}, h0 => {==})
    case Cd.Atom.glo{+xk}:
      Vc.atom.at(5n, b, b0 => Dr.Atom.is_eq(Cd.Atom.glo{xk}, b0), b0 => {Cd.Atom.glo{xk} == b0 : Cd.Atom}, h, {==},
        yk => h0 => eq1(List<&2, Word(8n)>, Cd.Atom, z => Cd.Atom.glo{z}, xk, yk, K.same.eq(xk, yk, h0)))
    case Cd.Atom.bad{}:
      Vc.atom.at(6n, b, b0 => Dr.Atom.is_eq(Cd.Atom.bad{}, b0), b0 => {Cd.Atom.bad{} == b0 : Cd.Atom}, h, {==}, h0 => {==})

def atoms.eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>, +h: R.True(Dr.Atoms.is_eq(as, bs))) -> {as == bs : List<&2, Cd.Atom>}:
  match as bs:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+ya, +yr}: K.ff({Nil{} == Con{ya, yr} : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Nil{}: K.ff({Con{xa, xr} == Nil{} : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Con{+ya, +yr}:
      all2(Dr.Atom.is_eq(xa, ya), u => Dr.Atoms.is_eq(xr, yr), {Con{xa, xr} == Con{ya, yr} : List<&2, Cd.Atom>}, h,
        h1 => h2 => eq2(Cd.Atom, List<&2, Cd.Atom>, List<&2, Cd.Atom>, a0 => r0 => Con{a0, r0}, xa, ya, xr, yr, atom.eq(xa, ya, h1), atoms.eq(xr, yr, h2)))

def lit.eq(a: Cd.Val, b: Cd.Val, +h: R.True(Dr.Lit.is_eq(a, b))) -> {a == b : Cd.Val}:
  match a:
    case Cd.Val.lab{+xk}:
      Vc.val.at(0n, b, b0 => Dr.Lit.is_eq(Cd.Val.lab{xk}, b0), b0 => {Cd.Val.lab{xk} == b0 : Cd.Val}, h, {==},
        yk => h0 => eq1(List<&2, Word(8n)>, Cd.Val, z => Cd.Val.lab{z}, xk, yk, K.same.eq(xk, yk, h0)))
    case Cd.Val.rfl{}:
      Vc.val.at(1n, b, b0 => Dr.Lit.is_eq(Cd.Val.rfl{}, b0), b0 => {Cd.Val.rfl{} == b0 : Cd.Val}, h, {==}, h0 => {==})
    case Cd.Val.opq{}:
      K.ff({Cd.Val.opq{} == b : Cd.Val}, h)
    case Cd.Val.tup{+xq, +xa, +xb}:
      Vc.val.at(3n, b, b0 => Dr.Lit.is_eq(Cd.Val.tup{xq, xa, xb}, b0), b0 => {Cd.Val.tup{xq, xa, xb} == b0 : Cd.Val}, h, {==},
        yq => ya => yb => h0 => all3(Nt.Quan.is_eq(xq, yq), Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb),
          {Cd.Val.tup{xq, xa, xb} == Cd.Val.tup{yq, ya, yb} : Cd.Val}, h0,
          h1 => h2 => h3 => eq3(Bk.Quan, Cd.Val, Cd.Val, Cd.Val, q0 => a0 => b0 => Cd.Val.tup{q0, a0, b0},
            xq, yq, xa, ya, xb, yb, quan.eq(xq, yq, h1), lit.eq(xa, ya, h2), lit.eq(xb, yb, h3))))
    case Cd.Val.fun{+xd, +xf, +xw}:
      K.ff({Cd.Val.fun{xd, xf, xw} == b : Cd.Val}, h)
    case Cd.Val.exp{+xf, +xw}:
      K.ff({Cd.Val.exp{xf, xw} == b : Cd.Val}, h)
    case Cd.Val.pap{+xk, +xd, +xw}:
      K.ff({Cd.Val.pap{xk, xd, xw} == b : Cd.Val}, h)
    case Cd.Val.nil{}:
      K.ff({Cd.Val.nil{} == b : Cd.Val}, h)
    case Cd.Val.con{+xa, +xb}:
      K.ff({Cd.Val.con{xa, xb} == b : Cd.Val}, h)

def code.eq(a: Cd.Code, b: Cd.Code, +h: R.True(Dr.Code.is_eq(a, b))) -> {a == b : Cd.Code}:
  match a:
    case Cd.Code.ret{+xa}:
      Vc.code.at(0n, b, b0 => Dr.Code.is_eq(Cd.Code.ret{xa}, b0), b0 => {Cd.Code.ret{xa} == b0 : Cd.Code}, h, {==},
        ya => h0 => eq1(Cd.Atom, Cd.Code, z => Cd.Code.ret{z}, xa, ya, atom.eq(xa, ya, h0)))
    case Cd.Code.lit{+xv}:
      Vc.code.at(1n, b, b0 => Dr.Code.is_eq(Cd.Code.lit{xv}, b0), b0 => {Cd.Code.lit{xv} == b0 : Cd.Code}, h, {==},
        yv => h0 => eq1(Cd.Val, Cd.Code, z => Cd.Code.lit{z}, xv, yv, lit.eq(xv, yv, h0)))
    case Cd.Code.eval{+xa}:
      Vc.code.at(2n, b, b0 => Dr.Code.is_eq(Cd.Code.eval{xa}, b0), b0 => {Cd.Code.eval{xa} == b0 : Cd.Code}, h, {==},
        ya => h0 => eq1(Cd.Atom, Cd.Code, z => Cd.Code.eval{z}, xa, ya, atom.eq(xa, ya, h0)))
    case Cd.Code.app{+xd, +xf, +xx}:
      Vc.code.at(3n, b, b0 => Dr.Code.is_eq(Cd.Code.app{xd, xf, xx}, b0), b0 => {Cd.Code.app{xd, xf, xx} == b0 : Cd.Code}, h, {==},
        yd => yf => yx => h0 => all3(Nt.Bool.is_eq(xd, yd), Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xx, yx),
          {Cd.Code.app{xd, xf, xx} == Cd.Code.app{yd, yf, yx} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(Bool, Cd.Atom, Cd.Atom, Cd.Code, d0 => f0 => x0 => Cd.Code.app{d0, f0, x0},
            xd, yd, xf, yf, xx, yx, bool.eq(xd, yd, h1), atom.eq(xf, yf, h2), atom.eq(xx, yx, h3))))
    case Cd.Code.apply{+xd, +xf, +xx}:
      Vc.code.at(4n, b, b0 => Dr.Code.is_eq(Cd.Code.apply{xd, xf, xx}, b0), b0 => {Cd.Code.apply{xd, xf, xx} == b0 : Cd.Code}, h, {==},
        yd => yf => yx => h0 => all3(Nt.Bool.is_eq(xd, yd), Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xx, yx),
          {Cd.Code.apply{xd, xf, xx} == Cd.Code.apply{yd, yf, yx} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(Bool, Cd.Atom, Cd.Atom, Cd.Code, d0 => f0 => x0 => Cd.Code.apply{d0, f0, x0},
            xd, yd, xf, yf, xx, yx, bool.eq(xd, yd, h1), atom.eq(xf, yf, h2), atom.eq(xx, yx, h3))))
    case Cd.Code.call{+xk, +xs}:
      Vc.code.at(5n, b, b0 => Dr.Code.is_eq(Cd.Code.call{xk, xs}, b0), b0 => {Cd.Code.call{xk, xs} == b0 : Cd.Code}, h, {==},
        yk => ys => h0 => all2(Nm.Name.same(xk, yk), u => Dr.Atoms.is_eq(xs, ys),
          {Cd.Code.call{xk, xs} == Cd.Code.call{yk, ys} : Cd.Code}, h0,
          h1 => h2 => eq2(List<&2, Word(8n)>, List<&2, Cd.Atom>, Cd.Code, k0 => s0 => Cd.Code.call{k0, s0},
            xk, yk, xs, ys, K.same.eq(xk, yk, h1), atoms.eq(xs, ys, h2))))
    case Cd.Code.jump{+xk}:
      Vc.code.at(6n, b, b0 => Dr.Code.is_eq(Cd.Code.jump{xk}, b0), b0 => {Cd.Code.jump{xk} == b0 : Cd.Code}, h, {==},
        yk => h0 => eq1(List<&2, Word(8n)>, Cd.Code, z => Cd.Code.jump{z}, xk, yk, K.same.eq(xk, yk, h0)))
    case Cd.Code.push{+xf, +xs, +xc}:
      Vc.code.at(7n, b, b0 => Dr.Code.is_eq(Cd.Code.push{xf, xs, xc}, b0), b0 => {Cd.Code.push{xf, xs, xc} == b0 : Cd.Code}, h, {==},
        yf => ys => yc => h0 => all3(Dr.Atoms.is_eq(xs, ys), Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.push{xf, xs, xc} == Cd.Code.push{yf, ys, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(List<&2, Cd.Atom>, Cd.Code, Cd.Code, Cd.Code, s0 => f0 => c0 => Cd.Code.push{f0, s0, c0},
            xs, ys, xf, yf, xc, yc, atoms.eq(xs, ys, h1), code.eq(xf, yf, h2), code.eq(xc, yc, h3))))
    case Cd.Code.tup{+xq, +xx, +xy, +xc}:
      Vc.code.at(8n, b, b0 => Dr.Code.is_eq(Cd.Code.tup{xq, xx, xy, xc}, b0), b0 => {Cd.Code.tup{xq, xx, xy, xc} == b0 : Cd.Code}, h, {==},
        yq => yx => yy => yc => h0 => all4(Nt.Quan.is_eq(xq, yq), Dr.Atom.is_eq(xx, yx), Dr.Atom.is_eq(xy, yy), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.tup{xq, xx, xy, xc} == Cd.Code.tup{yq, yx, yy, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => h4 => eq4(Bk.Quan, Cd.Atom, Cd.Atom, Cd.Code, Cd.Code, q0 => x0 => y0 => c0 => Cd.Code.tup{q0, x0, y0, c0},
            xq, yq, xx, yx, xy, yy, xc, yc, quan.eq(xq, yq, h1), atom.eq(xx, yx, h2), atom.eq(xy, yy, h3), code.eq(xc, yc, h4))))
    case Cd.Code.con{+xx, +xy, +xc}:
      Vc.code.at(9n, b, b0 => Dr.Code.is_eq(Cd.Code.con{xx, xy, xc}, b0), b0 => {Cd.Code.con{xx, xy, xc} == b0 : Cd.Code}, h, {==},
        yx => yy => yc => h0 => all3(Dr.Atom.is_eq(xx, yx), Dr.Atom.is_eq(xy, yy), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.con{xx, xy, xc} == Cd.Code.con{yx, yy, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(Cd.Atom, Cd.Atom, Cd.Code, Cd.Code, x0 => y0 => c0 => Cd.Code.con{x0, y0, c0},
            xx, yx, xy, yy, xc, yc, atom.eq(xx, yx, h1), atom.eq(xy, yy, h2), code.eq(xc, yc, h3))))
    case Cd.Code.clo{+xd, +xf, +xs, +xc}:
      Vc.code.at(10n, b, b0 => Dr.Code.is_eq(Cd.Code.clo{xd, xf, xs, xc}, b0), b0 => {Cd.Code.clo{xd, xf, xs, xc} == b0 : Cd.Code}, h, {==},
        yd => yf => ys => yc => h0 => all4(Nt.Bool.is_eq(xd, yd), Dr.Atoms.is_eq(xs, ys), Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.clo{xd, xf, xs, xc} == Cd.Code.clo{yd, yf, ys, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => h4 => eq4(Bool, List<&2, Cd.Atom>, Cd.Code, Cd.Code, Cd.Code, d0 => s0 => f0 => c0 => Cd.Code.clo{d0, f0, s0, c0},
            xd, yd, xs, ys, xf, yf, xc, yc, bool.eq(xd, yd, h1), atoms.eq(xs, ys, h2), code.eq(xf, yf, h3), code.eq(xc, yc, h4))))
    case Cd.Code.exp{+xf, +xs, +xc}:
      Vc.code.at(11n, b, b0 => Dr.Code.is_eq(Cd.Code.exp{xf, xs, xc}, b0), b0 => {Cd.Code.exp{xf, xs, xc} == b0 : Cd.Code}, h, {==},
        yf => ys => yc => h0 => all3(Dr.Atoms.is_eq(xs, ys), Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.exp{xf, xs, xc} == Cd.Code.exp{yf, ys, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(List<&2, Cd.Atom>, Cd.Code, Cd.Code, Cd.Code, s0 => f0 => c0 => Cd.Code.exp{f0, s0, c0},
            xs, ys, xf, yf, xc, yc, atoms.eq(xs, ys, h1), code.eq(xf, yf, h2), code.eq(xc, yc, h3))))
    case Cd.Code.pap{+xk, +xd, +xx, +xc}:
      Vc.code.at(12n, b, b0 => Dr.Code.is_eq(Cd.Code.pap{xk, xd, xx, xc}, b0), b0 => {Cd.Code.pap{xk, xd, xx, xc} == b0 : Cd.Code}, h, {==},
        yk => yd => yx => yc => h0 => all4(Nt.Bool.is_eq(xd, yd), Dr.Atom.is_eq(xx, yx), Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.pap{xk, xd, xx, xc} == Cd.Code.pap{yk, yd, yx, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => h4 => eq4(Bool, Cd.Atom, List<&2, Word(8n)>, Cd.Code, Cd.Code, d0 => x0 => k0 => c0 => Cd.Code.pap{k0, d0, x0, c0},
            xd, yd, xx, yx, xk, yk, xc, yc, bool.eq(xd, yd, h1), atom.eq(xx, yx, h2), K.same.eq(xk, yk, h3), code.eq(xc, yc, h4))))
    case Cd.Code.open{+xx, +xc}:
      Vc.code.at(13n, b, b0 => Dr.Code.is_eq(Cd.Code.open{xx, xc}, b0), b0 => {Cd.Code.open{xx, xc} == b0 : Cd.Code}, h, {==},
        yx => yc => h0 => all2(Dr.Atom.is_eq(xx, yx), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.open{xx, xc} == Cd.Code.open{yx, yc} : Cd.Code}, h0,
          h1 => h2 => eq2(Cd.Atom, Cd.Code, Cd.Code, x0 => c0 => Cd.Code.open{x0, c0},
            xx, yx, xc, yc, atom.eq(xx, yx, h1), code.eq(xc, yc, h2))))
    case Cd.Code.split{+xd, +xx, +xc}:
      Vc.code.at(14n, b, b0 => Dr.Code.is_eq(Cd.Code.split{xd, xx, xc}, b0), b0 => {Cd.Code.split{xd, xx, xc} == b0 : Cd.Code}, h, {==},
        yd => yx => yc => h0 => all3(Nt.Bool.is_eq(xd, yd), Dr.Atom.is_eq(xx, yx), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.split{xd, xx, xc} == Cd.Code.split{yd, yx, yc} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(Bool, Cd.Atom, Cd.Code, Cd.Code, d0 => x0 => c0 => Cd.Code.split{d0, x0, c0},
            xd, yd, xx, yx, xc, yc, bool.eq(xd, yd, h1), atom.eq(xx, yx, h2), code.eq(xc, yc, h3))))
    case Cd.Code.unpair{+xx, +xc}:
      Vc.code.at(15n, b, b0 => Dr.Code.is_eq(Cd.Code.unpair{xx, xc}, b0), b0 => {Cd.Code.unpair{xx, xc} == b0 : Cd.Code}, h, {==},
        yx => yc => h0 => all2(Dr.Atom.is_eq(xx, yx), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.unpair{xx, xc} == Cd.Code.unpair{yx, yc} : Cd.Code}, h0,
          h1 => h2 => eq2(Cd.Atom, Cd.Code, Cd.Code, x0 => c0 => Cd.Code.unpair{x0, c0},
            xx, yx, xc, yc, atom.eq(xx, yx, h1), code.eq(xc, yc, h2))))
    case Cd.Code.data{+xx, +xc}:
      Vc.code.at(16n, b, b0 => Dr.Code.is_eq(Cd.Code.data{xx, xc}, b0), b0 => {Cd.Code.data{xx, xc} == b0 : Cd.Code}, h, {==},
        yx => yc => h0 => all2(Dr.Atom.is_eq(xx, yx), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.data{xx, xc} == Cd.Code.data{yx, yc} : Cd.Code}, h0,
          h1 => h2 => eq2(Cd.Atom, Cd.Code, Cd.Code, x0 => c0 => Cd.Code.data{x0, c0},
            xx, yx, xc, yc, atom.eq(xx, yx, h1), code.eq(xc, yc, h2))))
    case Cd.Code.mat{+xx, +xk, +xh, +xm}:
      Vc.code.at(17n, b, b0 => Dr.Code.is_eq(Cd.Code.mat{xx, xk, xh, xm}, b0), b0 => {Cd.Code.mat{xx, xk, xh, xm} == b0 : Cd.Code}, h, {==},
        yx => yk => yh => ym => h0 => all4(Dr.Atom.is_eq(xx, yx), Nm.Name.same(xk, yk), Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym),
          {Cd.Code.mat{xx, xk, xh, xm} == Cd.Code.mat{yx, yk, yh, ym} : Cd.Code}, h0,
          h1 => h2 => h3 => h4 => eq4(Cd.Atom, List<&2, Word(8n)>, Cd.Code, Cd.Code, Cd.Code, x0 => k0 => h00 => m0 => Cd.Code.mat{x0, k0, h00, m0},
            xx, yx, xk, yk, xh, yh, xm, ym, atom.eq(xx, yx, h1), K.same.eq(xk, yk, h2), code.eq(xh, yh, h3), code.eq(xm, ym, h4))))
    case Cd.Code.case{+xx, +xk, +xr, +xh, +xm}:
      Vc.code.at(18n, b, b0 => Dr.Code.is_eq(Cd.Code.case{xx, xk, xr, xh, xm}, b0), b0 => {Cd.Code.case{xx, xk, xr, xh, xm} == b0 : Cd.Code}, h, {==},
        yx => yk => yr => yh => ym => h0 => all5(Dr.Atom.is_eq(xx, yx), Nm.Name.same(xk, yk), Nat.is_eq(xr, yr), Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym),
          {Cd.Code.case{xx, xk, xr, xh, xm} == Cd.Code.case{yx, yk, yr, yh, ym} : Cd.Code}, h0,
          h1 => h2 => h3 => h4 => h5 => eq5(Cd.Atom, List<&2, Word(8n)>, Nat, Cd.Code, Cd.Code, Cd.Code,
            x0 => k0 => r0 => h00 => m0 => Cd.Code.case{x0, k0, r0, h00, m0},
            xx, yx, xk, yk, xr, yr, xh, yh, xm, ym, atom.eq(xx, yx, h1), K.same.eq(xk, yk, h2), N.eq.nat(xr, yr, h3), code.eq(xh, yh, h4), code.eq(xm, ym, h5))))
    case Cd.Code.rfl{+xx, +xc}:
      Vc.code.at(19n, b, b0 => Dr.Code.is_eq(Cd.Code.rfl{xx, xc}, b0), b0 => {Cd.Code.rfl{xx, xc} == b0 : Cd.Code}, h, {==},
        yx => yc => h0 => all2(Dr.Atom.is_eq(xx, yx), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.rfl{xx, xc} == Cd.Code.rfl{yx, yc} : Cd.Code}, h0,
          h1 => h2 => eq2(Cd.Atom, Cd.Code, Cd.Code, x0 => c0 => Cd.Code.rfl{x0, c0},
            xx, yx, xc, yc, atom.eq(xx, yx, h1), code.eq(xc, yc, h2))))
    case Cd.Code.min{+xx, +xy}:
      Vc.code.at(20n, b, b0 => Dr.Code.is_eq(Cd.Code.min{xx, xy}, b0), b0 => {Cd.Code.min{xx, xy} == b0 : Cd.Code}, h, {==},
        yx => yy => h0 => all2(Dr.Atom.is_eq(xx, yx), u => Dr.Atom.is_eq(xy, yy),
          {Cd.Code.min{xx, xy} == Cd.Code.min{yx, yy} : Cd.Code}, h0,
          h1 => h2 => eq2(Cd.Atom, Cd.Atom, Cd.Code, x0 => y0 => Cd.Code.min{x0, y0},
            xx, yx, xy, yy, atom.eq(xx, yx, h1), atom.eq(xy, yy, h2))))
    case Cd.Code.cut{+xs, +xc}:
      Vc.code.at(21n, b, b0 => Dr.Code.is_eq(Cd.Code.cut{xs, xc}, b0), b0 => {Cd.Code.cut{xs, xc} == b0 : Cd.Code}, h, {==},
        ys => yc => h0 => all2(Dr.Atoms.is_eq(xs, ys), u => Dr.Code.is_eq(xc, yc),
          {Cd.Code.cut{xs, xc} == Cd.Code.cut{ys, yc} : Cd.Code}, h0,
          h1 => h2 => eq2(List<&2, Cd.Atom>, Cd.Code, Cd.Code, s0 => c0 => Cd.Code.cut{s0, c0},
            xs, ys, xc, yc, atoms.eq(xs, ys, h1), code.eq(xc, yc, h2))))
    case Cd.Code.more{+xx, +xh, +xm}:
      Vc.code.at(22n, b, b0 => Dr.Code.is_eq(Cd.Code.more{xx, xh, xm}, b0), b0 => {Cd.Code.more{xx, xh, xm} == b0 : Cd.Code}, h, {==},
        yx => yh => ym => h0 => all3(Dr.Atom.is_eq(xx, yx), Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym),
          {Cd.Code.more{xx, xh, xm} == Cd.Code.more{yx, yh, ym} : Cd.Code}, h0,
          h1 => h2 => h3 => eq3(Cd.Atom, Cd.Code, Cd.Code, Cd.Code, x0 => h00 => m0 => Cd.Code.more{x0, h00, m0},
            xx, yx, xh, yh, xm, ym, atom.eq(xx, yx, h1), code.eq(xh, yh, h2), code.eq(xm, ym, h3))))
    case Cd.Code.stuck{}:
      Vc.code.at(23n, b, b0 => Dr.Code.is_eq(Cd.Code.stuck{}, b0), b0 => {Cd.Code.stuck{} == b0 : Cd.Code}, h, {==}, h0 => {==})

# Tables
# ------

def node.eq(a: Dr.Node, b: Dr.Node, +h: R.True(Dr.Node.is_eq(a, b))) -> {a == b : Dr.Node}:
  match a:
    case Dr.Node.any{}:
      Vd.node.at(0n, b, b0 => Dr.Node.is_eq(Dr.Node.any{}, b0), b0 => {Dr.Node.any{} == b0 : Dr.Node}, h, {==}, h0 => {==})
    case Dr.Node.tup{+xq, +xx, +xy}:
      Vd.node.at(1n, b, b0 => Dr.Node.is_eq(Dr.Node.tup{xq, xx, xy}, b0), b0 => {Dr.Node.tup{xq, xx, xy} == b0 : Dr.Node}, h, {==},
        yq => yx => yy => h0 => all3(Nt.Quan.is_eq(xq, yq), Dr.Sym.is_eq(xx, yx), u => Dr.Sym.is_eq(xy, yy),
          {Dr.Node.tup{xq, xx, xy} == Dr.Node.tup{yq, yx, yy} : Dr.Node}, h0,
          h1 => h2 => h3 => eq3(Bk.Quan, Dr.Sym, Dr.Sym, Dr.Node, q0 => x0 => y0 => Dr.Node.tup{q0, x0, y0},
            xq, yq, xx, yx, xy, yy, quan.eq(xq, yq, h1), Q.sym.eq(xx, yx, h2), Q.sym.eq(xy, yy, h3))))
    case Dr.Node.row{+xs}:
      Vd.node.at(2n, b, b0 => Dr.Node.is_eq(Dr.Node.row{xs}, b0), b0 => {Dr.Node.row{xs} == b0 : Dr.Node}, h, {==},
        ys => h0 => eq1(List<&2, Dr.Sym>, Dr.Node, z => Dr.Node.row{z}, xs, ys, Q.syms.eq(xs, ys, h0)))
    case Dr.Node.ctor{+xk, +xs}:
      Vd.node.at(3n, b, b0 => Dr.Node.is_eq(Dr.Node.ctor{xk, xs}, b0), b0 => {Dr.Node.ctor{xk, xs} == b0 : Dr.Node}, h, {==},
        yk => ys => h0 => all2(Nm.Name.same(xk, yk), u => Dr.Syms.is_eq(xs, ys),
          {Dr.Node.ctor{xk, xs} == Dr.Node.ctor{yk, ys} : Dr.Node}, h0,
          h1 => h2 => eq2(List<&2, Word(8n)>, List<&2, Dr.Sym>, Dr.Node, k0 => s0 => Dr.Node.ctor{k0, s0},
            xk, yk, xs, ys, K.same.eq(xk, yk, h1), Q.syms.eq(xs, ys, h2))))
    case Dr.Node.norm{+xa}:
      K.ff({Dr.Node.norm{xa} == b : Dr.Node}, h)
    case Dr.Node.view{+xk, +xs}:
      K.ff({Dr.Node.view{xk, xs} == b : Dr.Node}, h)
    case Dr.Node.two{+xl, +xa, +xb}:
      K.ff({Dr.Node.two{xl, xa, xb} == b : Dr.Node}, h)
    case Dr.Node.fun{+xd, +xf, +xs}:
      Vd.node.at(7n, b, b0 => Dr.Node.is_eq(Dr.Node.fun{xd, xf, xs}, b0), b0 => {Dr.Node.fun{xd, xf, xs} == b0 : Dr.Node}, h, {==},
        yd => yf => ys => h0 => all3(Nt.Bool.is_eq(xd, yd), Dr.Syms.is_eq(xs, ys), u => Dr.Code.is_eq(xf, yf),
          {Dr.Node.fun{xd, xf, xs} == Dr.Node.fun{yd, yf, ys} : Dr.Node}, h0,
          h1 => h2 => h3 => eq3(Bool, List<&2, Dr.Sym>, Cd.Code, Dr.Node, d0 => s0 => f0 => Dr.Node.fun{d0, f0, s0},
            xd, yd, xs, ys, xf, yf, bool.eq(xd, yd, h1), Q.syms.eq(xs, ys, h2), code.eq(xf, yf, h3))))
    case Dr.Node.pap{+xk, +xd, +xp}:
      Vd.node.at(8n, b, b0 => Dr.Node.is_eq(Dr.Node.pap{xk, xd, xp}, b0), b0 => {Dr.Node.pap{xk, xd, xp} == b0 : Dr.Node}, h, {==},
        yk => yd => yp => h0 => all3(Nt.Bool.is_eq(xd, yd), Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xp, yp),
          {Dr.Node.pap{xk, xd, xp} == Dr.Node.pap{yk, yd, yp} : Dr.Node}, h0,
          h1 => h2 => h3 => eq3(Bool, List<&2, Word(8n)>, Dr.Sym, Dr.Node, d0 => k0 => p0 => Dr.Node.pap{k0, d0, p0},
            xd, yd, xk, yk, xp, yp, bool.eq(xd, yd, h1), K.same.eq(xk, yk, h2), Q.sym.eq(xp, yp, h3))))
    case Dr.Node.exp{+xf, +xs}:
      Vd.node.at(9n, b, b0 => Dr.Node.is_eq(Dr.Node.exp{xf, xs}, b0), b0 => {Dr.Node.exp{xf, xs} == b0 : Dr.Node}, h, {==},
        yf => ys => h0 => all2(Dr.Syms.is_eq(xs, ys), u => Dr.Code.is_eq(xf, yf),
          {Dr.Node.exp{xf, xs} == Dr.Node.exp{yf, ys} : Dr.Node}, h0,
          h1 => h2 => eq2(List<&2, Dr.Sym>, Cd.Code, Dr.Node, s0 => f0 => Dr.Node.exp{f0, s0},
            xs, ys, xf, yf, Q.syms.eq(xs, ys, h1), code.eq(xf, yf, h2))))
    case Dr.Node.part{+xx, +xf, +xj}:
      K.ff({Dr.Node.part{xx, xf, xj} == b : Dr.Node}, h)
    case Dr.Node.rest{+xx, +xi}:
      K.ff({Dr.Node.rest{xx, xi} == b : Dr.Node}, h)
    case Dr.Node.tail{+xx, +xi, +xs}:
      K.ff({Dr.Node.tail{xx, xi, xs} == b : Dr.Node}, h)
    case Dr.Node.open{+xi}:
      K.ff({Dr.Node.open{xi} == b : Dr.Node}, h)
    case Dr.Node.prim{+xp, +xa, +xb}:
      K.ff({Dr.Node.prim{xp, xa, xb} == b : Dr.Node}, h)
    case Dr.Node.pick{+xr, +xa, +xb, +xc, +xd}:
      K.ff({Dr.Node.pick{xr, xa, xb, xc, xd} == b : Dr.Node}, h)

def ent.eq(a: Dr.Ent, b: Dr.Ent, +h: R.True(Dr.Ent.is_eq(a, b))) -> {a == b : Dr.Ent}:
  match a b:
    case Dr.Ent{+xa, +xn, +xs, +xu} Dr.Ent{+ya, +yn, +ys, +yu}:
      all4(Dr.Sort.is_eq(xs, ys), Dr.Atom.at_eq(xa, ya), Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn),
        {Dr.Ent{xa, xn, xs, xu} == Dr.Ent{ya, yn, ys, yu} : Dr.Ent}, h,
        h1 => h2 => h3 => h4 => eq4(Dr.Sort, Maybe<&2, Fl.Atom>, Maybe<&2, Nat>, Dr.Node, Dr.Ent,
          s0 => a0 => u0 => n0 => Dr.Ent{a0, n0, s0, u0},
          xs, ys, xa, ya, xu, yu, xn, yn, sort.eq(xs, ys, h1), at.eq(xa, ya, h2), up.eq(xu, yu, h3), node.eq(xn, yn, h4)))

def maybe.eq(a: Maybe<&2, Dr.Ent>, b: Maybe<&2, Dr.Ent>, +h: R.True(Dr.Ent.maybe_eq(a, b))) -> {a == b : Maybe<&2, Dr.Ent>}:
  match a b:
    case Some{+x} Some{+y}: eq1(Dr.Ent, Maybe<&2, Dr.Ent>, z => Some{z}, x, y, ent.eq(x, y, h))
    case None{} None{}: {==}
    case Some{+x} None{}: K.ff({Some{x} == None{} : Maybe<&2, Dr.Ent>}, h)
    case None{} Some{+y}: K.ff({None{} == Some{y} : Maybe<&2, Dr.Ent>}, h)

def ents.eq(as: Tr.Tree<Maybe<&2, Dr.Ent>>, bs: Tr.Tree<Maybe<&2, Dr.Ent>>, +h: R.True(Dr.Ents.is_eq(as, bs))) -> {as == bs : Tr.Tree<Maybe<&2, Dr.Ent>>}:
  match as bs:
    case Tr.Tree.none{} Tr.Tree.none{}: {==}
    case Tr.Tree.none{} Tr.Tree.node{+ye, +yl, +yr}: K.ff({Tr.Tree.none{} == Tr.Tree.node{ye, yl, yr} : Tr.Tree<Maybe<&2, Dr.Ent>>}, h)
    case Tr.Tree.node{+xe, +xl, +xr} Tr.Tree.none{}: K.ff({Tr.Tree.node{xe, xl, xr} == Tr.Tree.none{} : Tr.Tree<Maybe<&2, Dr.Ent>>}, h)
    case Tr.Tree.node{+xe, +xl, +xr} Tr.Tree.node{+ye, +yl, +yr}:
      all3(Dr.Ent.maybe_eq(xe, ye), Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr),
        {Tr.Tree.node{xe, xl, xr} == Tr.Tree.node{ye, yl, yr} : Tr.Tree<Maybe<&2, Dr.Ent>>}, h,
        h1 => h2 => h3 => eq3(Maybe<&2, Dr.Ent>, Tr.Tree<Maybe<&2, Dr.Ent>>, Tr.Tree<Maybe<&2, Dr.Ent>>, Tr.Tree<Maybe<&2, Dr.Ent>>,
          e0 => l0 => r0 => Tr.Tree.node{e0, l0, r0},
          xe, ye, xl, yl, xr, yr, maybe.eq(xe, ye, h1), ents.eq(xl, yl, h2), ents.eq(xr, yr, h3)))

def tab.eq(a: Dr.Tab, b: Dr.Tab, +h: R.True(Dr.Tab.is_eq(a, b))) -> {a == b : Dr.Tab}:
  match a b:
    case Dr.Tab{+xe, +xm, +xn} Dr.Tab{+ye, +ym, +yn}:
      all3(Nat.is_eq(xm, ym), Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye),
        {Dr.Tab{xe, xm, xn} == Dr.Tab{ye, ym, yn} : Dr.Tab}, h,
        h1 => h2 => h3 => eq3(Nat, Nat, Tr.Tree<Maybe<&2, Dr.Ent>>, Dr.Tab, m0 => n0 => e0 => Dr.Tab{e0, m0, n0},
          xm, ym, xn, yn, xe, ye, N.eq.nat(xm, ym, h1), N.eq.nat(xn, yn, h2), ents.eq(xe, ye, h3)))

# Templates
# ---------

def frs.eq(as: List<&2, Dr.Fr>, bs: List<&2, Dr.Fr>, +h: R.True(Dr.Frs.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Fr>}:
  match as bs:
    case Nil{} Nil{}: {==}
    case Nil{} Con{Dr.Fr{+yf, +yw, +yk}, +yr}: K.ff({Nil{} == Con{Dr.Fr{yf, yw, yk}, yr} : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Nil{}: K.ff({Con{Dr.Fr{xf, xw, xk}, xr} == Nil{} : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Con{Dr.Fr{+yf, +yw, +yk}, +yr}:
      all4(Dr.Mark.is_eq(xk, yk), Dr.Syms.is_eq(xw, yw), Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf),
        {Con{Dr.Fr{xf, xw, xk}, xr} == Con{Dr.Fr{yf, yw, yk}, yr} : List<&2, Dr.Fr>}, h,
        h1 => h2 => h3 => h4 => eq4(Dr.Mark, List<&2, Dr.Sym>, List<&2, Dr.Fr>, Cd.Code, List<&2, Dr.Fr>,
          k0 => w0 => r0 => f0 => Con{Dr.Fr{f0, w0, k0}, r0},
          xk, yk, xw, yw, xr, yr, xf, yf, mark.eq(xk, yk, h1), Q.syms.eq(xw, yw, h2), frs.eq(xr, yr, h3), code.eq(xf, yf, h4)))

def body.eq(a: Dr.Body, b: Dr.Body, +h: R.True(Dr.Body.is_eq(a, b))) -> {a == b : Dr.Body}:
  match a:
    case Dr.Body.fun{+xf, +xw}:
      Vd.body.at(0n, b, b0 => Dr.Body.is_eq(Dr.Body.fun{xf, xw}, b0), b0 => {Dr.Body.fun{xf, xw} == b0 : Dr.Body}, h, {==},
        yf => yw => h0 => all2(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf),
          {Dr.Body.fun{xf, xw} == Dr.Body.fun{yf, yw} : Dr.Body}, h0,
          h1 => h2 => eq2(List<&2, Dr.Sym>, Cd.Code, Dr.Body, w0 => f0 => Dr.Body.fun{f0, w0},
            xw, yw, xf, yf, Q.syms.eq(xw, yw, h1), code.eq(xf, yf, h2))))
    case Dr.Body.pap{+xk, +xd, +xa}:
      Vd.body.at(1n, b, b0 => Dr.Body.is_eq(Dr.Body.pap{xk, xd, xa}, b0), b0 => {Dr.Body.pap{xk, xd, xa} == b0 : Dr.Body}, h, {==},
        yk => yd => ya => h0 => all3(Nt.Bool.is_eq(xd, yd), Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk),
          {Dr.Body.pap{xk, xd, xa} == Dr.Body.pap{yk, yd, ya} : Dr.Body}, h0,
          h1 => h2 => h3 => eq3(Bool, Dr.Sym, List<&2, Word(8n)>, Dr.Body, d0 => a0 => k0 => Dr.Body.pap{k0, d0, a0},
            xd, yd, xa, ya, xk, yk, bool.eq(xd, yd, h1), Q.sym.eq(xa, ya, h2), K.same.eq(xk, yk, h3))))
    case Dr.Body.args{+xk, +xa}:
      Vd.body.at(2n, b, b0 => Dr.Body.is_eq(Dr.Body.args{xk, xa}, b0), b0 => {Dr.Body.args{xk, xa} == b0 : Dr.Body}, h, {==},
        yk => ya => h0 => all2(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk),
          {Dr.Body.args{xk, xa} == Dr.Body.args{yk, ya} : Dr.Body}, h0,
          h1 => h2 => eq2(Dr.Sym, List<&2, Word(8n)>, Dr.Body, a0 => k0 => Dr.Body.args{k0, a0},
            xa, ya, xk, yk, Q.sym.eq(xa, ya, h1), K.same.eq(xk, yk, h2))))
    case Dr.Body.frs{+xr}:
      Vd.body.at(3n, b, b0 => Dr.Body.is_eq(Dr.Body.frs{xr}, b0), b0 => {Dr.Body.frs{xr} == b0 : Dr.Body}, h, {==},
        yr => h0 => eq1(List<&2, Dr.Fr>, Dr.Body, z => Dr.Body.frs{z}, xr, yr, frs.eq(xr, yr, h0)))
    case Dr.Body.go{+xc, +xw, +xr, +xn}:
      Vd.body.at(4n, b, b0 => Dr.Body.is_eq(Dr.Body.go{xc, xw, xr, xn}, b0), b0 => {Dr.Body.go{xc, xw, xr, xn} == b0 : Dr.Body}, h, {==},
        yc => yw => yr => yn => h0 => all4(Nat.is_eq(xn, yn), Dr.Syms.is_eq(xw, yw), Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr),
          {Dr.Body.go{xc, xw, xr, xn} == Dr.Body.go{yc, yw, yr, yn} : Dr.Body}, h0,
          h1 => h2 => h3 => h4 => eq4(Nat, List<&2, Dr.Sym>, Cd.Code, List<&2, Dr.Fr>, Dr.Body,
            n0 => w0 => c0 => r0 => Dr.Body.go{c0, w0, r0, n0},
            xn, yn, xw, yw, xc, yc, xr, yr, N.eq.nat(xn, yn, h1), Q.syms.eq(xw, yw, h2), code.eq(xc, yc, h3), frs.eq(xr, yr, h4))))

def tpl.eq(a: Dr.Tpl, b: Dr.Tpl, +h: R.True(Dr.Tpl.is_eq(a, b))) -> {a == b : Dr.Tpl}:
  match a b:
    case Dr.Tpl{+xw, +xb, +xt, +xs} Dr.Tpl{+yw, +yb, +yt, +ys}:
      all4(Nt.Bool.is_eq(xs, ys), Fl.Way.is_eq(xw, yw), Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb),
        {Dr.Tpl{xw, xb, xt, xs} == Dr.Tpl{yw, yb, yt, ys} : Dr.Tpl}, h,
        h1 => h2 => h3 => h4 => eq4(Bool, Fl.Way, Dr.Tab, Dr.Body, Dr.Tpl,
          s0 => w0 => t0 => b0 => Dr.Tpl{w0, b0, t0, s0},
          xs, ys, xw, yw, xt, yt, xb, yb, bool.eq(xs, ys, h1), way.eq(xw, yw, h2), tab.eq(xt, yt, h3), body.eq(xb, yb, h4)))

def W.tpl.same(a, b, h):
  tpl.eq(a, b, h)
