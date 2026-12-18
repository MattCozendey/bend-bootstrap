# co.*: what the copy loop's finish (lp.f.out) needs that does not speak of
# the loop: the fv sum of the finished cell, the checks of a node's copy, and
# the facts of a term's copy (Canon.term of Term.subst) by its former.
import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../heap/spec.bend as Hp
import ./copy.bend as P

# -----------------------------------------------------------------------------
# the fv sum of the finish (Fn.copy.fv_part), as lp.f.st11 writes it
# -----------------------------------------------------------------------------

def co.e4(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_ne(c, 524287))), c, U32.sub(t1, t2))

def co.e3(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_gt(U32.sub(t1, t2), c))), c, co.e4(c, t1, t2))

def co.e2(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_gt(t1, t2))), c, co.e3(c, t1, t2))

def co.st11(+c: U32, +t1: U32, +t2: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Bool.to_u32(U32.is_eq(t1, 524287))), co.e2(c, t1, t2), 524287)

# the fv of the finished cell after both parts: z2, z3 say a part is absent
def co.F(+z2: Bool, +z3: Bool, +a2: U32, +b2: U32, +a3: U32, +b3: U32) -> U32:
  Bool.pick(U32, z3, Bool.pick(U32, z2, 0, co.st11(0, a2, b2)),
    co.st11(Bool.pick(U32, z2, 0, co.st11(0, a2, b2)), a3, b3))

# the fv as the view sums it (V.fv.kids)
def co.G(+z2: Bool, +z3: Bool, +a2: U32, +b2: U32, +a3: U32, +b3: U32) -> U32:
  U32.max(Bool.pick(U32, z2, 0, Mc.Img.down(a2, b2)), Bool.pick(U32, z3, 0, Mc.Img.down(a3, b3)))

def co.nsub_le(x: Nat, y: Nat) -> N.Le(Nat.sub(x, y), x):
  match x y:
    case 0n _:
      N.le_refl(0n)
    case 1n++a 0n:
      N.le_refl(1n+a)
    case 1n++a 1n++b:
      N.le_succ(Nat.sub(a, b), a, co.nsub_le(a, b))

def co.ne_f(+a: U32, +b: U32, +h: {U32.is_ne(a, b) == False{} : Bool}) -> {a == b : U32}:
  K.bool.case(U32.is_eq(a, b), {a == b : U32},
    ht => P.cp.u32_is_eq_ok(a, b, ht),
    hf => K.bool.tf({a == b : U32}, (%hf : {Bool.not(_) == False{} : Bool}; h)))

# max(c, d) is c when d is not above c
def co.max_l(+c: U32, +d: U32, +h: {U32.is_gt(d, c) == False{} : Bool}) -> {U32.max(c, d) == c : U32}:
  K.bool.case(U32.is_gt(c, d), {U32.max(c, d) == c : U32},
    ht => P.cp.u32_max_of_gt(c, d, ht),
    hf => (
      +hcd = P.cp.u32_not_gt_le(c, d, hf)
      +edc = P.cp.u32_to_nat_inj(d, c, P.cp.nat_le_antisym(U32.to_nat(d), U32.to_nat(c), P.cp.u32_not_gt_le(d, c, h), hcd))
      Equal.trans(U32, U32.max(c, d), d, c, P.cp.u32_max_of_le(c, d, Z.le.to(c, d, hcd)), edc)))

# a - b is at most a
def co.sub_le(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(U32.sub(a, b)), U32.to_nat(a)):
  +hba = N.weaken(U32.to_nat(b), U32.to_nat(a), P.cp.u32_gt_to_nat(a, b, h))
  N.le_rw_l(Nat.sub(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(U32.sub(a, b)), U32.to_nat(a),
    Equal.sym(Nat, U32.to_nat(U32.sub(a, b)), Nat.sub(U32.to_nat(a), U32.to_nat(b)), P.cp.u32_sub_nat(a, b, hba)),
    co.nsub_le(U32.to_nat(a), U32.to_nat(b)))

# Img.down stays at most fv_max
def co.down_le(+t: U32, +b: U32, +ht: {U32.is_le(t, 524287) == True{} : Bool}) ->
  {U32.is_le(Mc.Img.down(t, b), 524287) == True{} : Bool}:
  K.bool.case(U32.is_eq(t, 524287), {U32.is_le(Mc.Img.down(t, b), 524287) == True{} : Bool},
    h1 => (%Equal.sym(Bool, U32.is_eq(t, 524287), True{}, h1) :
      {U32.is_le(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t, b), U32.sub(t, b), 0)), 524287) == True{} : Bool}; {==}),
    h1 => (
      %Equal.sym(Bool, U32.is_eq(t, 524287), False{}, h1) :
        {U32.is_le(Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t, b), U32.sub(t, b), 0)), 524287) == True{} : Bool}
      K.bool.case(U32.is_gt(t, b), {U32.is_le(Bool.pick(U32, U32.is_gt(t, b), U32.sub(t, b), 0), 524287) == True{} : Bool},
        h2 => (%Equal.sym(Bool, U32.is_gt(t, b), True{}, h2) : {U32.is_le(Bool.pick(U32, _, U32.sub(t, b), 0), 524287) == True{} : Bool};
          Z.le.to(U32.sub(t, b), 524287, N.le_trans(U32.to_nat(U32.sub(t, b)), U32.to_nat(t), U32.to_nat(524287),
            co.sub_le(t, b, h2), Z.le.of(t, 524287, ht)))),
        h2 => (%Equal.sym(Bool, U32.is_gt(t, b), False{}, h2) : {U32.is_le(Bool.pick(U32, _, U32.sub(t, b), 0), 524287) == True{} : Bool}; {==}))))

# the e3 step of st11: t1 - t2 is d, above t2
def co.st11_e3(+c: U32, +t1: U32, +t2: U32, +hc: {U32.is_le(c, 524287) == True{} : Bool},
  +ht: {U32.is_le(t1, 524287) == True{} : Bool}, +h2: {U32.is_gt(t1, t2) == True{} : Bool}) ->
  {co.e3(c, t1, t2) == U32.max(c, U32.sub(t1, t2)) : U32}:
  +d = U32.sub(t1, t2)
  K.bool.case(U32.is_gt(d, c), {co.e3(c, t1, t2) == U32.max(c, d) : U32},
    h3 => (
      %Equal.sym(Bool, U32.is_gt(d, c), True{}, h3) : {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), c, co.e4(c, t1, t2)) == U32.max(c, d) : U32}
      +hcd = Z.le.to(c, d, N.weaken(U32.to_nat(c), U32.to_nat(d), P.cp.u32_gt_to_nat(d, c, h3)))
      K.bool.case(U32.is_ne(c, 524287), {co.e4(c, t1, t2) == U32.max(c, d) : U32},
        h4 => (
          %Equal.sym(Bool, U32.is_ne(c, 524287), True{}, h4) : {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), c, d) == U32.max(c, d) : U32}
          Equal.sym(U32, U32.max(c, d), d, P.cp.u32_max_of_le(c, d, hcd))),
        h4 => (
          +ec = co.ne_f(c, 524287, h4)
          +hgt = {(%ec : N.Le(1n+U32.to_nat(_), U32.to_nat(d)); P.cp.u32_gt_to_nat(d, c, h3)) : N.Le(1n+U32.to_nat(524287), U32.to_nat(d))}
          Empty.absurd({co.e4(c, t1, t2) == U32.max(c, d) : U32},
            N.not_succ_le(U32.to_nat(524287), N.le_trans(1n+U32.to_nat(524287), U32.to_nat(d), U32.to_nat(524287), hgt,
              N.le_trans(U32.to_nat(d), U32.to_nat(t1), U32.to_nat(524287), co.sub_le(t1, t2, h2), Z.le.of(t1, 524287, ht)))))))),
    h3 => (
      %Equal.sym(Bool, U32.is_gt(d, c), False{}, h3) : {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), c, co.e4(c, t1, t2)) == U32.max(c, d) : U32}
      Equal.sym(U32, U32.max(c, d), c, co.max_l(c, d, h3))))

# st11 is max(c, down(t1, t2)) while c and t1 are at most fv_max
def co.st11_max(+c: U32, +t1: U32, +t2: U32, +hc: {U32.is_le(c, 524287) == True{} : Bool},
  +ht: {U32.is_le(t1, 524287) == True{} : Bool}) -> {co.st11(c, t1, t2) == U32.max(c, Mc.Img.down(t1, t2)) : U32}:
  K.bool.case(U32.is_eq(t1, 524287), {co.st11(c, t1, t2) == U32.max(c, Mc.Img.down(t1, t2)) : U32},
    h1 => (
      %Equal.sym(Bool, U32.is_eq(t1, 524287), True{}, h1) :
        {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), co.e2(c, t1, t2), 524287) ==
          U32.max(c, Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t1, t2), U32.sub(t1, t2), 0))) : U32}
      Equal.sym(U32, U32.max(c, 524287), 524287, P.cp.u32_max_of_le(c, 524287, hc))),
    h1 => (
      %Equal.sym(Bool, U32.is_eq(t1, 524287), False{}, h1) :
        {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), co.e2(c, t1, t2), 524287) ==
          U32.max(c, Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(t1, t2), U32.sub(t1, t2), 0))) : U32}
      K.bool.case(U32.is_gt(t1, t2), {co.e2(c, t1, t2) == U32.max(c, Bool.pick(U32, U32.is_gt(t1, t2), U32.sub(t1, t2), 0)) : U32},
        h2 => (
          %Equal.sym(Bool, U32.is_gt(t1, t2), True{}, h2) :
            {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), c, co.e3(c, t1, t2)) == U32.max(c, Bool.pick(U32, _, U32.sub(t1, t2), 0)) : U32}
          co.st11_e3(c, t1, t2, hc, ht, h2)),
        h2 => (
          %Equal.sym(Bool, U32.is_gt(t1, t2), False{}, h2) :
            {Bool.pick(U32, U32.is_zero(Bool.to_u32(_)), c, co.e3(c, t1, t2)) == U32.max(c, Bool.pick(U32, _, U32.sub(t1, t2), 0)) : U32}
          Equal.sym(U32, U32.max(c, 0), c, P.cp.u32_max_zero_r(c))))))

def co.pk_le(z: Bool, +a: U32, +h: {U32.is_le(a, 524287) == True{} : Bool}) ->
  {U32.is_le(Bool.pick(U32, z, 0, a), 524287) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      h

# the first part's fv
def co.fv_c1(+z2: Bool, +a2: U32, +b2: U32, +ha2: {U32.is_le(a2, 524287) == True{} : Bool}) ->
  {Bool.pick(U32, z2, 0, co.st11(0, a2, b2)) == Bool.pick(U32, z2, 0, Mc.Img.down(a2, b2)) : U32}:
  Equal.cong(U32, U32, w => Bool.pick(U32, z2, 0, w), co.st11(0, a2, b2), Mc.Img.down(a2, b2),
    Equal.trans(U32, co.st11(0, a2, b2), U32.max(0, Mc.Img.down(a2, b2)), Mc.Img.down(a2, b2),
      co.st11_max(0, a2, b2, {==}, ha2), P.cp.u32_max_zero_l(Mc.Img.down(a2, b2))))

# the finish's fv is the view's
def co.fvalg(+z2: Bool, z3: Bool, +a2: U32, +b2: U32, +a3: U32, +b3: U32,
  +ha2: {U32.is_le(a2, 524287) == True{} : Bool}, +ha3: {U32.is_le(a3, 524287) == True{} : Bool}) ->
  {co.F(z2, z3, a2, b2, a3, b3) == co.G(z2, z3, a2, b2, a3, b3) : U32}:
  match z3:
    case True{}:
      +v2 = Bool.pick(U32, z2, 0, Mc.Img.down(a2, b2))
      Equal.trans(U32, Bool.pick(U32, z2, 0, co.st11(0, a2, b2)), v2, U32.max(v2, 0), co.fv_c1(z2, a2, b2, ha2),
        Equal.sym(U32, U32.max(v2, 0), v2, P.cp.u32_max_zero_r(v2)))
    case False{}:
      +v2 = Bool.pick(U32, z2, 0, Mc.Img.down(a2, b2))
      %Equal.sym(U32, Bool.pick(U32, z2, 0, co.st11(0, a2, b2)), v2, co.fv_c1(z2, a2, b2, ha2)) :
        {co.st11(_, a3, b3) == U32.max(v2, Mc.Img.down(a3, b3)) : U32}
      co.st11_max(v2, a3, b3, co.pk_le(z2, Mc.Img.down(a2, b2), co.down_le(a2, b2, ha2)), ha3)

# the view's fv is at most fv_max
def co.G_le(+z2: Bool, +z3: Bool, +a2: U32, +b2: U32, +a3: U32, +b3: U32,
  +ha2: {U32.is_le(a2, 524287) == True{} : Bool}, +ha3: {U32.is_le(a3, 524287) == True{} : Bool}) ->
  {U32.is_le(co.G(z2, z3, a2, b2, a3, b3), 524287) == True{} : Bool}:
  P.cp.u32_max_le_bound(Bool.pick(U32, z2, 0, Mc.Img.down(a2, b2)), Bool.pick(U32, z3, 0, Mc.Img.down(a3, b3)), 524287,
    co.pk_le(z2, Mc.Img.down(a2, b2), co.down_le(a2, b2, ha2)), co.pk_le(z3, Mc.Img.down(a3, b3), co.down_le(a3, b3, ha3)))

# the bit test of a 0/1 word is the test of the word
def co.zb(+y: U32) -> {U32.is_zero(Bool.to_u32(U32.is_ne(y, 0))) == U32.is_zero(y) : Bool}:
  K.bool.case(U32.is_zero(y), {U32.is_zero(Bool.to_u32(U32.is_ne(y, 0))) == U32.is_zero(y) : Bool},
    h => (%Equal.sym(Bool, U32.is_zero(y), True{}, h) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == _ : Bool}; {==}),
    h => (%Equal.sym(Bool, U32.is_zero(y), False{}, h) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == _ : Bool}; {==}))

# a value at most fv_max is kept by the 19 low bits
def co.and_fv(+a: U32, +h: {U32.is_le(a, 524287) == True{} : Bool}) -> {U32.and(a, 524287) == a : U32}:
  P.cp.and_low_mask(a, 19n, 524287, P.cp.u32_lt_of_le_lt(a, 524287, U32.shln(1, 19n), h, {==}), {==})

# -----------------------------------------------------------------------------
# the checks of a node: V.chk from its parts
# -----------------------------------------------------------------------------

def co.chk_i(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h1: {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool},
  +h2: {Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool},
  +h3: {Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  +h4: {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()) == True{} : Bool},
  +h5: {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +h6: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  +h7: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +h8: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  +A1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +A2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +A3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +A4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +A5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +A6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +A7 = Hp.V.fv.ok(m, c)
  +A8 = Hp.V.st.ok(m, c)
  K.bool.and_i(A1 && A2 && A3 && A4 && A5 && A6 && A7, A8,
    K.bool.and_i(A1 && A2 && A3 && A4 && A5 && A6, A7,
      K.bool.and_i(A1 && A2 && A3 && A4 && A5, A6,
        K.bool.and_i(A1 && A2 && A3 && A4, A5,
          K.bool.and_i(A1 && A2 && A3, A4,
            K.bool.and_i(A1 && A2, A3, K.bool.and_i(A1, A2, h1, h2), h3), h4), h5), h6), h7), h8)

# -----------------------------------------------------------------------------
# a read never gives an auxiliary pair cell
# -----------------------------------------------------------------------------

def co.vtag_lt19(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 19) == True{} : Bool}:
  match t:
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

def co.lt_le(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  Z.lt.to(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), Z.lt.of(a, b, h1), Z.le.of(b, c, h2)))

def co.vtag_of_lt23(+tg: U32, +h: {U32.is_lt(Hp.V.tag.of(tg), 19) == True{} : Bool}) -> {U32.is_lt(tg, 23) == True{} : Bool}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {U32.is_lt(tg, 23) == True{} : Bool},
    hy => P.cp.u32_lt_of_le_lt(tg, 22, 23, K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hy), {==}),
    hn => co.lt_le(tg, 19, 23, (%hn : {U32.is_lt(Bool.pick(U32, _, 10, tg), 19) == True{} : Bool}; h), {==}))

# the cell of a read is below the auxiliary tags
def co.tm_lt23(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_lt(Hp.Tg(m, c), 23) == True{} : Bool}:
  +etg = Hp.view.tag(g, x, m, c, d, t, etm)
  co.vtag_of_lt23(Hp.Tg(m, c), Equal.trans(Bool, U32.is_lt(Hp.V.tag.of(Hp.Tg(m, c)), 19), U32.is_lt(Hp.V.tag(t), 19), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t), etg), co.vtag_lt19(t)))

# an auxiliary tag is not below 23
def co.ax_ge(+tg: U32, +h: {U32.is_eq(tg, 23) || U32.is_eq(tg, 24) == True{} : Bool}) -> {U32.is_lt(tg, 23) == False{} : Bool}:
  P.cp.or_elim(U32.is_eq(tg, 23), U32.is_eq(tg, 24), {U32.is_lt(tg, 23) == False{} : Bool}, h,
    h23 => (%Equal.sym(U32, tg, 23, P.cp.u32_is_eq_ok(tg, 23, h23)) : {U32.is_lt(_, 23) == False{} : Bool}; {==}),
    h24 => (%Equal.sym(U32, tg, 24, P.cp.u32_is_eq_ok(tg, 24, h24)) : {U32.is_lt(_, 23) == False{} : Bool}; {==}))

# -----------------------------------------------------------------------------
# a node's copy keeps its former: the checks that read only the former
# -----------------------------------------------------------------------------

def co.q_out(+q: U32, u: Bk.Term, +ts: List<&2, Bk.Term>, +d: Nat,
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.V.tag(u))) == False{} : Bool}) ->
  {Hp.V.q.ok(q, C.Canon.term(El.Term.subst(u, ts, d), d)) == Hp.V.q.ok(q, u) : Bool}:
  match u:
    case Bk.Term.Var{v0}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Var{v0}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Var{v0}) : Bool}, hmk)
    case Bk.Term.Ref{v0}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Ref{v0}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Ref{v0}) : Bool}, hmk)
    case Bk.Term.Ann{v0, v1}:
      {==}
    case Bk.Term.Let{v0, v1, v2}:
      {==}
    case Bk.Term.Typ{v0}:
      {==}
    case Bk.Term.Min{v0, v1}:
      {==}
    case Bk.Term.All{v0, v1, v2}:
      {==}
    case Bk.Term.Lam{v0, v1}:
      {==}
    case Bk.Term.App{v0, v1, v2}:
      {==}
    case Bk.Term.Sig{v0, v1, v2}:
      {==}
    case Bk.Term.Tup{v0, v1, v2}:
      {==}
    case Bk.Term.Prj{v0}:
      {==}
    case Bk.Term.Enu{v0}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Enu{v0}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Enu{v0}) : Bool}, hmk)
    case Bk.Term.Lab{v0}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Lab{v0}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Lab{v0}) : Bool}, hmk)
    case Bk.Term.Mat{v0, v1, v2}:
      {==}
    case Bk.Term.Efq{}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Efq{}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Efq{}) : Bool}, hmk)
    case Bk.Term.Eql{v0, v1, v2}:
      {==}
    case Bk.Term.Rfl{}:
      K.bool.tf({Hp.V.q.ok(q, C.Canon.term(El.Term.subst(Bk.Term.Rfl{}, ts, d), d)) == Hp.V.q.ok(q, Bk.Term.Rfl{}) : Bool}, hmk)
    case Bk.Term.Rwt{v0, v1, v2}:
      {==}

def co.dat_out(u: Bk.Term, +ts: List<&2, Bk.Term>, +d: Nat,
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.V.tag(u))) == False{} : Bool},
  +h10: {U32.is_eq(Hp.V.tag(u), 10) == False{} : Bool}) ->
  {El.Term.is_data(C.Canon.term(El.Term.subst(u, ts, d), d)) == False{} : Bool}:
  match u:
    case Bk.Term.Var{v0}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Var{v0}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Ref{v0}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Ref{v0}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Ann{v0, v1}:
      {==}
    case Bk.Term.Let{v0, v1, v2}:
      {==}
    case Bk.Term.Typ{v0}:
      {==}
    case Bk.Term.Min{v0, v1}:
      {==}
    case Bk.Term.All{v0, v1, v2}:
      {==}
    case Bk.Term.Lam{v0, v1}:
      {==}
    case Bk.Term.App{v0, v1, v2}:
      {==}
    case Bk.Term.Sig{v0, v1, v2}:
      {==}
    case Bk.Term.Tup{v0, v1, v2}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Tup{v0, v1, v2}, ts, d), d)) == False{} : Bool}, h10)
    case Bk.Term.Prj{v0}:
      {==}
    case Bk.Term.Enu{v0}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Enu{v0}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Lab{v0}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Lab{v0}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Mat{v0, v1, v2}:
      {==}
    case Bk.Term.Efq{}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Efq{}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Eql{v0, v1, v2}:
      {==}
    case Bk.Term.Rfl{}:
      K.bool.tf({El.Term.is_data(C.Canon.term(El.Term.subst(Bk.Term.Rfl{}, ts, d), d)) == False{} : Bool}, hmk)
    case Bk.Term.Rwt{v0, v1, v2}:
      {==}

def co.leaf_out(+x: Hp.Cx, +z: Bool, +z2: Bool, +n2: U32, +n2b: U32, +n3: U32, +n3b: U32, +d1: Nat, +d: Nat, u: Bk.Term,
  +ts: List<&2, Bk.Term>,
  +hmk: {U32.is_zero(Hs.Tbl.mask(Hp.V.tag(u))) == False{} : Bool},
  hn: @+h14: {U32.is_eq(Hp.V.tag(u), 14) == True{} : Bool} -> {n2b == n2 : U32},
  +hl: {Hp.V.leaf.ok(x, z, n2, n3, d1, u) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(u, ts, d), d)) == True{} : Bool}:
  match u:
    case Bk.Term.Var{v0}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Var{v0}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Ref{v0}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Ref{v0}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Ann{v0, v1}:
      {==}
    case Bk.Term.Let{v0, v1, v2}:
      {==}
    case Bk.Term.Typ{v0}:
      {==}
    case Bk.Term.Min{v0, v1}:
      {==}
    case Bk.Term.All{v0, v1, v2}:
      {==}
    case Bk.Term.Lam{v0, v1}:
      {==}
    case Bk.Term.App{v0, v1, v2}:
      {==}
    case Bk.Term.Sig{v0, v1, v2}:
      {==}
    case Bk.Term.Tup{v0, v1, v2}:
      {==}
    case Bk.Term.Prj{v0}:
      {==}
    case Bk.Term.Enu{v0}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Enu{v0}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Lab{v0}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Lab{v0}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Mat{v0, v1, v2}:
      %Equal.sym(U32, n2b, n2, hn({==})) :
        {Hp.V.leaf.ok(x, z2, _, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Mat{v0, v1, v2}, ts, d), d)) == True{} : Bool}
      hl
    case Bk.Term.Efq{}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Efq{}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Eql{v0, v1, v2}:
      {==}
    case Bk.Term.Rfl{}:
      K.bool.tf({Hp.V.leaf.ok(x, z2, n2b, n3b, d, C.Canon.term(El.Term.subst(Bk.Term.Rfl{}, ts, d), d)) == True{} : Bool}, hmk)
    case Bk.Term.Rwt{v0, v1, v2}:
      {==}

# -----------------------------------------------------------------------------
# reads and builds
# -----------------------------------------------------------------------------

# the fv sums agree when their present parts do
def co.G_eq(z2: Bool, z3: Bool, +a2: U32, +a2b: U32, +b2: U32, +a3: U32, +a3b: U32, +b3: U32,
  h2: @+h: {z2 == False{} : Bool} -> {a2 == a2b : U32},
  h3: @+h: {z3 == False{} : Bool} -> {a3 == a3b : U32}) ->
  {co.G(z2, z3, a2, b2, a3, b3) == co.G(z2, z3, a2b, b2, a3b, b3) : U32}:
  match z2 z3:
    case True{} True{}:
      {==}
    case True{} False{}:
      %h3({==}) : {co.G(True{}, False{}, a2, b2, a3, b3) == co.G(True{}, False{}, a2b, b2, _, b3) : U32}
      {==}
    case False{} True{}:
      %h2({==}) : {co.G(False{}, True{}, a2, b2, a3, b3) == co.G(False{}, True{}, _, b2, a3b, b3) : U32}
      {==}
    case False{} False{}:
      %h2({==}) : {co.G(False{}, False{}, a2, b2, a3, b3) == co.G(False{}, False{}, _, b2, a3b, b3) : U32}
      %h3({==}) : {co.G(False{}, False{}, a2, b2, a3, b3) == co.G(False{}, False{}, a2, b2, _, b3) : U32}
      {==}

# the parts of a two-part build
def co.mk2_inv(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>},
  cont: @+a: Bk.Term -> @+b: Bk.Term -> @+e1: {r1 == Some{a} : Maybe<&2, Bk.Term>} -> @+e2: {r2 == Some{b} : Maybe<&2, Bk.Term>} ->
    @+et: {k(a, b) == t : Bk.Term} -> G) -> G:
  match r1 r2:
    case Some{+a} Some{+b}:
      cont(a, b, {==}, {==}, P.cp.some_eq(Bk.Term, k(a, b), t, e))
    case None{} _:
      P.cp.none_ne_some(Bk.Term, G, t, e)
    case Some{_} None{}:
      P.cp.none_ne_some(Bk.Term, G, t, e)

# a read's DATA flag is its term's
def co.deq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +hc = Hp.view.chk(g, x, m, c, d, t, etm)
  +A1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +A2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +A3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +A4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +A5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +A6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +A7 = Hp.V.fv.ok(m, c)
  +A8 = Hp.V.st.ok(m, c)
  +h7 = K.bool.and_l(A1 && A2 && A3 && A4 && A5 && A6 && A7, A8, hc)
  +h6 = K.bool.and_l(A1 && A2 && A3 && A4 && A5 && A6, A7, h7)
  +h5 = K.bool.and_l(A1 && A2 && A3 && A4 && A5, A6, h6)
  +h4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, h5)
  +h3 = K.bool.and_l(A1 && A2 && A3, A4, h4)
  +h2 = K.bool.and_l(A1 && A2, A3, h3)
  P.cp.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t), K.bool.and_r(A1, A2, h2))

# -----------------------------------------------------------------------------
# the finished header: its fv, its flags
# -----------------------------------------------------------------------------

# a word with no bit from 13 has nothing above 13
def co.s13(+D: U32, +h: {U32.and(D, 4294959104) == 0 : U32}) -> {U32.shrn(D, 13n) == 0 : U32}:
  Equal.trans(U32, U32.shrn(D, 13n), U32.and(U32.shrn(D, 13n), 524287), 0,
    Equal.sym(U32, U32.and(U32.shrn(D, 13n), 524287), U32.shrn(D, 13n), co.and_fv(U32.shrn(D, 13n), P.cp.u32_shrn_13_le_max(D))),
    Equal.trans(U32, U32.and(U32.shrn(D, 13n), 524287), U32.shrn(U32.and(D, 4294959104), 13n), 0,
      Equal.sym(U32, U32.shrn(U32.and(D, 4294959104), 13n), U32.and(U32.shrn(D, 13n), U32.shrn(4294959104, 13n)), Hs.mask.shr_and(D, 4294959104, 13n)),
      Equal.cong(U32, U32, w => U32.shrn(w, 13n), U32.and(D, 4294959104), 0, h)))

def co.hlo(+f0: U32) -> {U32.and(U32.and(f0, 255), 4294959104) == 0 : U32}:
  Equal.trans(U32, U32.and(U32.and(f0, 255), 4294959104), U32.and(f0, U32.and(255, 4294959104)), 0,
    Hs.mask.and_and(f0, 255, 4294959104), Hs.mask.and_zero(f0))

# the fv of a header made of a low byte, the flags D and the fv c
def co.fvh(+f0: U32, +D: U32, +c: U32, +hD: {U32.and(D, 4294959104) == 0 : U32}, +hc: {U32.is_le(c, 524287) == True{} : Bool}) ->
  {U32.shrn(U32.or(U32.or(U32.and(f0, 255), D), U32.shln(c, U32.to_nat(U32.and(13, 31)))), 13n) == c : U32}:
  +lo = U32.and(f0, 255)
  +hi = U32.shln(c, U32.to_nat(U32.and(13, 31)))
  %Equal.sym(U32, U32.shrn(U32.or(U32.or(lo, D), hi), 13n), U32.or(U32.shrn(U32.or(lo, D), 13n), U32.shrn(hi, 13n)), Hs.mask.shr_or(U32.or(lo, D), hi, 13n)) :
    {_ == c : U32}
  %Equal.sym(U32, U32.shrn(U32.or(lo, D), 13n), U32.or(U32.shrn(lo, 13n), U32.shrn(D, 13n)), Hs.mask.shr_or(lo, D, 13n)) :
    {U32.or(_, U32.shrn(hi, 13n)) == c : U32}
  %Equal.sym(U32, U32.shrn(lo, 13n), 0, co.s13(lo, co.hlo(f0))) : {U32.or(U32.or(_, U32.shrn(D, 13n)), U32.shrn(hi, 13n)) == c : U32}
  %Equal.sym(U32, U32.shrn(D, 13n), 0, co.s13(D, hD)) : {U32.or(U32.or(0, _), U32.shrn(hi, 13n)) == c : U32}
  %Equal.sym(U32, U32.shrn(hi, 13n), U32.and(c, U32.shrn(4294967295, 13n)), Hs.mask.shr_shl(c, 13n)) : {U32.or(U32.or(0, 0), _) == c : U32}
  Equal.trans(U32, U32.or(0, U32.and(c, 524287)), U32.and(c, 524287), c, Hs.mask.zero_or(U32.and(c, 524287)), co.and_fv(c, hc))

# a flag test b of such a header is the test of D
def co.hdrd(+f0: U32, +D: U32, +c: U32, +b: U32, +h255: {U32.and(255, b) == 0 : U32},
  +hs: {U32.shrn(b, U32.to_nat(U32.and(13, 31))) == 0 : U32}) ->
  {U32.and(U32.or(U32.or(U32.and(f0, 255), D), U32.shln(c, U32.to_nat(U32.and(13, 31)))), b) == U32.and(D, b) : U32}:
  +sh = U32.to_nat(U32.and(13, 31))
  +lo = U32.and(f0, 255)
  +hi = U32.shln(c, sh)
  +ehi : {U32.and(hi, b) == 0 : U32} =
    Equal.trans(U32, U32.and(hi, b), U32.shln(U32.and(c, U32.shrn(b, sh)), sh), 0, Hs.mask.and_shl(c, sh, b),
      (%Equal.sym(U32, U32.shrn(b, sh), 0, hs) : {U32.shln(U32.and(c, _), sh) == 0 : U32};
       Equal.cong(U32, U32, z => U32.shln(z, sh), U32.and(c, 0), 0, Hs.mask.and_zero(c))))
  +elo : {U32.and(lo, b) == 0 : U32} =
    Equal.trans(U32, U32.and(lo, b), U32.and(f0, U32.and(255, b)), 0, Hs.mask.and_and(f0, 255, b),
      (%Equal.sym(U32, U32.and(255, b), 0, h255) : {U32.and(f0, _) == 0 : U32}; Hs.mask.and_zero(f0)))
  %Equal.sym(U32, U32.and(U32.or(U32.or(lo, D), hi), b), U32.or(U32.and(U32.or(lo, D), b), U32.and(hi, b)), Hs.mask.and_or(U32.or(lo, D), hi, b)) :
    {_ == U32.and(D, b) : U32}
  %Equal.sym(U32, U32.and(U32.or(lo, D), b), U32.or(U32.and(lo, b), U32.and(D, b)), Hs.mask.and_or(lo, D, b)) :
    {U32.or(_, U32.and(hi, b)) == U32.and(D, b) : U32}
  %Equal.sym(U32, U32.and(lo, b), 0, elo) : {U32.or(U32.or(_, U32.and(D, b)), U32.and(hi, b)) == U32.and(D, b) : U32}
  %Equal.sym(U32, U32.and(hi, b), 0, ehi) : {U32.or(U32.or(0, U32.and(D, b)), _) == U32.and(D, b) : U32}
  Equal.trans(U32, U32.or(U32.or(0, U32.and(D, b)), 0), U32.or(0, U32.and(D, b)), U32.and(D, b),
    Hs.mask.or_zero(U32.or(0, U32.and(D, b))), Hs.mask.zero_or(U32.and(D, b)))

# the DATA bit of the flags D2, whether or not the VALUE bit is on
def co.d512(c: Bool, +D: U32) -> {U32.and(Bool.pick(U32, c, D, U32.or(D, 256)), 512) == U32.and(D, 512) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.trans(U32, U32.and(U32.or(D, 256), 512), U32.or(U32.and(D, 512), U32.and(256, 512)), U32.and(D, 512),
        Hs.mask.and_or(D, 256, 512), Hs.mask.or_zero(U32.and(D, 512)))

# the VALUE bit of the flags D2
def co.dv(c: Bool, +D: U32, +hD: {U32.and(D, 256) == 0 : U32}) ->
  {U32.is_ne(U32.and(Bool.pick(U32, c, D, U32.or(D, 256)), 256), 0) == Bool.not(c) : Bool}:
  match c:
    case True{}:
      %Equal.sym(U32, U32.and(D, 256), 0, hD) : {U32.is_ne(_, 0) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(U32, U32.and(U32.or(D, 256), 256), U32.or(U32.and(D, 256), U32.and(256, 256)), Hs.mask.and_or(D, 256, 256)) :
        {U32.is_ne(_, 0) == True{} : Bool}
      %Equal.sym(U32, U32.and(D, 256), 0, hD) : {U32.is_ne(U32.or(_, U32.and(256, 256)), 0) == True{} : Bool}
      {==}

def co.nzb(b: Bool) -> {Bool.not(U32.is_zero(Bool.to_u32(b))) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def co.pk512(c: Bool) -> {U32.is_ne(U32.and(Bool.pick(U32, c, 512, 0), 512), 0) == c : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# a quantity is not live when its bits are 0
def co.ql(+q: U32) -> {Bool.not(El.Quan.live(Hp.V.quan(q))) == U32.is_eq(q, 0) : Bool}:
  K.bool.case(U32.is_eq(q, 0), {Bool.not(El.Quan.live(Hp.V.quan(q))) == U32.is_eq(q, 0) : Bool},
    h => (%Equal.sym(Bool, U32.is_eq(q, 0), True{}, h) :
      {Bool.not(El.Quan.live(Bool.pick(Bk.Quan, _, Bk.Quan.Q0{}, Bool.pick(Bk.Quan, U32.is_eq(q, 1), Bk.Quan.Q1{}, Bk.Quan.Q2{})))) == _ : Bool}; {==}),
    h => (
      %Equal.sym(Bool, U32.is_eq(q, 0), False{}, h) :
        {Bool.not(El.Quan.live(Bool.pick(Bk.Quan, _, Bk.Quan.Q0{}, Bool.pick(Bk.Quan, U32.is_eq(q, 1), Bk.Quan.Q1{}, Bk.Quan.Q2{})))) == _ : Bool}
      K.bool.case(U32.is_eq(q, 1), {Bool.not(El.Quan.live(Bool.pick(Bk.Quan, U32.is_eq(q, 1), Bk.Quan.Q1{}, Bk.Quan.Q2{}))) == False{} : Bool},
        h1 => (%Equal.sym(Bool, U32.is_eq(q, 1), True{}, h1) : {Bool.not(El.Quan.live(Bool.pick(Bk.Quan, _, Bk.Quan.Q1{}, Bk.Quan.Q2{}))) == False{} : Bool}; {==}),
        h1 => (%Equal.sym(Bool, U32.is_eq(q, 1), False{}, h1) : {Bool.not(El.Quan.live(Bool.pick(Bk.Quan, _, Bk.Quan.Q1{}, Bk.Quan.Q2{}))) == False{} : Bool}; {==}))))

# the view's tag 14 is the cell's tag 14
def co.tof14(+tg: U32, +h: {Hp.V.tag.of(tg) == 14 : U32}) -> {tg == 14 : U32}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == 14 : U32},
    hc => K.bool.ff({tg == 14 : U32}, Equal.cong(U32, Bool, w => U32.is_eq(w, 14), 10, 14,
      (%hc : {Bool.pick(U32, _, 10, tg) == 14 : U32}; h))),
    hc => (%hc : {Bool.pick(U32, _, 10, tg) == 14 : U32}; h))

# the view's fv, with four of its parts rewritten
def co.g4(+z2: Bool, +z2v: Bool, +z3: Bool, +z3v: Bool, +a2: U32, +b2: U32, +b2v: U32, +a3: U32, +b3: U32, +b3v: U32,
  +e1: {z2 == z2v : Bool}, +e2: {z3 == z3v : Bool}, +e3: {b2 == b2v : U32}, +e4: {b3 == b3v : U32}) ->
  {co.G(z2, z3, a2, b2, a3, b3) == co.G(z2v, z3v, a2, b2v, a3, b3v) : U32}:
  %e1 : {co.G(z2, z3, a2, b2, a3, b3) == co.G(_, z3v, a2, b2v, a3, b3v) : U32}
  %e2 : {co.G(z2, z3, a2, b2, a3, b3) == co.G(z2, _, a2, b2v, a3, b3v) : U32}
  %e3 : {co.G(z2, z3, a2, b2, a3, b3) == co.G(z2, z3, a2, _, a3, b3v) : U32}
  %e4 : {co.G(z2, z3, a2, b2, a3, b3) == co.G(z2, z3, a2, b2, a3, _) : U32}
  {==}

# the checks of a node, one by one
def co.chk_e(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
  k: @+h1: {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool} ->
    @+h2: {Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool} ->
    @+h3: {Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool} ->
    @+h4: {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()) == True{} : Bool} ->
    @+h5: {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool} ->
    @+h6: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool} ->
    @+h7: {Hp.V.fv.ok(m, c) == True{} : Bool} ->
    @+h8: {Hp.V.st.ok(m, c) == True{} : Bool} -> G) -> G:
  +A1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +A2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +A3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +A4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +A5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +A6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +A7 = Hp.V.fv.ok(m, c)
  +A8 = Hp.V.st.ok(m, c)
  +r7 = K.bool.and_l(A1 && A2 && A3 && A4 && A5 && A6 && A7, A8, h)
  +r6 = K.bool.and_l(A1 && A2 && A3 && A4 && A5 && A6, A7, r7)
  +r5 = K.bool.and_l(A1 && A2 && A3 && A4 && A5, A6, r6)
  +r4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, r5)
  +r3 = K.bool.and_l(A1 && A2 && A3, A4, r4)
  +r2 = K.bool.and_l(A1 && A2, A3, r3)
  k(K.bool.and_l(A1, A2, r2), K.bool.and_r(A1, A2, r2), K.bool.and_r(A1 && A2, A3, r3), K.bool.and_r(A1 && A2 && A3, A4, r4),
    K.bool.and_r(A1 && A2 && A3 && A4, A5, r5), K.bool.and_r(A1 && A2 && A3 && A4 && A5, A6, r6),
    K.bool.and_r(A1 && A2 && A3 && A4 && A5 && A6, A7, r7), K.bool.and_r(A1 && A2 && A3 && A4 && A5 && A6 && A7, A8, h))

# the view's tag has the cell's pointers
def co.mko(+tg: U32, +hmk: {U32.is_zero(Hs.Tbl.mask(tg)) == False{} : Bool}) -> {U32.is_zero(Hs.Tbl.mask(Hp.V.tag.of(tg))) == False{} : Bool}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {U32.is_zero(Hs.Tbl.mask(Hp.V.tag.of(tg))) == False{} : Bool},
    hc => (%Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), True{}, hc) : {U32.is_zero(Hs.Tbl.mask(Bool.pick(U32, _, 10, tg))) == False{} : Bool}; {==}),
    hc => (%Equal.sym(Bool, U32.is_le(19, tg) && U32.is_le(tg, 22), False{}, hc) : {U32.is_zero(Hs.Tbl.mask(Bool.pick(U32, _, 10, tg))) == False{} : Bool}; hmk))

def co.nor(b: Bool) -> {Bool.not(b) || b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
