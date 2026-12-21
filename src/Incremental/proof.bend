import Base
import ../Shared/shared.bend as Sd
import ./impl.bend as Inc

# Incremental Fuel Proofs (internal step-machine lemmas)
# ======================================================
#
# Reduces Fuel.advance (binary U32 stepping) to unary Fuel.iter over Nat,
# then proves Fuel.advance_bounds_left and Fuel.advance_resumable.

# Basic Nat / Bool lemmas
# -----------------------

def Fuel.tf(-A: Type, h: {True{} == False{} : Bool}) -> A:
  Empty.absurd(A, {(%h : {\{True: Unit; \{False: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def Fuel.ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Fuel.tf(A, Equal.sym(Bool, False{}, True{}, h))

def Fuel.nat_zero_ty(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+_:
      Empty

def Fuel.zero_ne_succ(-A: Type, +k: Nat, h: {0n == 1n+k : Nat}) -> A:
  Empty.absurd(A, {(%h : Fuel.nat_zero_ty(_); Unit{}) : Empty})

def Fuel.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def Fuel.succ_inj(+a: Nat, +b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, Fuel.pred, 1n+a, 1n+b, h)

def Fuel.add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      %Equal.sym(Nat, Nat.add(ap, 1n+b), 1n+Nat.add(ap, b), Fuel.add_succ(ap, b)) :
        {1n+_ == 1n+Nat.add(1n+ap, b) : Nat}
      {==}

def Fuel.nat_double(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      %Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), Fuel.add_succ(m, m)) :
        {2n+Nat.double(m) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(m), Nat.add(m, m), Fuel.nat_double(m))

def Fuel.double_add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      %Equal.sym(Nat, Nat.double(Nat.add(ap, b)), Nat.add(Nat.double(ap), Nat.double(b)), Fuel.double_add(ap, b)) :
        {2n+_ == Nat.add(Nat.double(1n+ap), Nat.double(b)) : Nat}
      {==}

def Fuel.nat_le_0(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Fuel.nat_le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      Fuel.nat_le_refl(m)

def Fuel.nat_le_succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Fuel.ft({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      Fuel.nat_le_succ(ap, bp, h)

def Fuel.nat_le_succ_pred(+a: Nat, +b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  Pair({b == 1n+Fuel.pred(b) : Nat}, {Nat.is_le(a, Fuel.pred(b)) == True{} : Bool}):
  match b:
    case 0n:
      Fuel.ft(Pair({0n == 1n : Nat}, {Nat.is_le(a, 0n) == True{} : Bool}), h)
    case 1n+bp:
      Tuple{{==}, h}

# Unary iteration reference
# -------------------------

def Fuel.iter(~S: Data, ~step: S -> Maybe<&2, S>, n: Nat, r: Inc.FuelResult<S>) -> Inc.FuelResult<S>:
  match n:
    case 0n:
      r
    case 1n+m:
      Fuel.iter(~S, ~step, m, Inc.Fuel.step_one(~S, ~step, r))

def Fuel.iter_add(~S: Data, ~step: S -> Maybe<&2, S>, a: Nat, +b: Nat, r: Inc.FuelResult<S>) ->
  {Fuel.iter(~S, ~step, b, Fuel.iter(~S, ~step, a, r)) == Fuel.iter(~S, ~step, Nat.add(a, b), r) : Inc.FuelResult<S>}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      Fuel.iter_add(~S, ~step, ap, b, Inc.Fuel.step_one(~S, ~step, r))

def Fuel.iter_fix(~S: Data, ~step: S -> Maybe<&2, S>, n: Nat, +s: S, +l: U32) ->
  {Fuel.iter(~S, ~step, n, Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}) ==
    Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l} : Inc.FuelResult<S>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      Fuel.iter_fix(~S, ~step, m, s, l)

def Fuel.bit_nat(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def Fuel.add_bit_assoc(b: Bool, nt: Nat) -> {Nat.add(Nat.add(Fuel.bit_nat(b), nt), nt) == Nat.add(Fuel.bit_nat(b), Nat.add(nt, nt)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def Fuel.wcon_to_nat(+p: Nat, b: Bool, +t: Word(p)) ->
  {Word.to_nat(1n+p, WCon{b, t}) == Nat.add(Fuel.bit_nat(b), Nat.add(Word.to_nat(p, t), Word.to_nat(p, t))) : Nat}:
  match b:
    case False{}:
      Fuel.nat_double(Word.to_nat(p, t))
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Word.to_nat(p, t)),
        Nat.add(Word.to_nat(p, t), Word.to_nat(p, t)), Fuel.nat_double(Word.to_nat(p, t)))

def Fuel.bit_eq_iter(~S: Data, ~step: S -> Maybe<&2, S>, b: Bool, r: Inc.FuelResult<S>) ->
  {Inc.Fuel.advance.bit(~S, ~step, b, r) == Fuel.iter(~S, ~step, Fuel.bit_nat(b), r) : Inc.FuelResult<S>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def Fuel.cmp_eq_fin(x: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, False{}, c)) == True{} : Bool}) ->
  Pair({x == False{} : Bool}, {Cmp.is_eq(c) == True{} : Bool}):
  match x c:
    case False{} LT{}:
      Fuel.ft(Pair({False{} == False{} : Bool}, {Cmp.is_eq(LT{}) == True{} : Bool}), h)
    case False{} EQ{}:
      Tuple{{==}, {==}}
    case False{} GT{}:
      Fuel.ft(Pair({False{} == False{} : Bool}, {Cmp.is_eq(GT{}) == True{} : Bool}), h)
    case True{} LT{}:
      Fuel.ft(Pair({True{} == False{} : Bool}, {Cmp.is_eq(LT{}) == True{} : Bool}), h)
    case True{} EQ{}:
      Fuel.ft(Pair({True{} == False{} : Bool}, {Cmp.is_eq(EQ{}) == True{} : Bool}), h)
    case True{} GT{}:
      Fuel.ft(Pair({True{} == False{} : Bool}, {Cmp.is_eq(GT{}) == True{} : Bool}), h)

def Fuel.zero_to_nat.of(+p: Nat, +x: Bool, +t: Word(p),
  pr: Pair({x == False{} : Bool}, {Cmp.is_eq(Word.cmp(p, t, Word.zero(p))) == True{} : Bool}),
  ih: {Cmp.is_eq(Word.cmp(p, t, Word.zero(p))) == True{} : Bool} -> {Word.to_nat(p, t) == 0n : Nat}) ->
  {Word.to_nat(1n+p, WCon{x, t}) == 0n : Nat}:
  match pr:
    case Tuple{hx, ht}:
      %Equal.sym(Bool, x, False{}, hx) : {Word.to_nat(1n+p, WCon{_, t}) == 0n : Nat}
      %Equal.sym(Nat, Word.to_nat(p, t), 0n, ih(ht)) : {Nat.double(_) == 0n : Nat}
      {==}

def Fuel.zero_to_nat(q: Nat, w: Word(q), h: {Sd.Word.is_zero(q, w) == True{} : Bool}) ->
  {Word.to_nat(q, w) == 0n : Nat}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+x, +t}:
          Fuel.zero_to_nat.of(p, x, t, Fuel.cmp_eq_fin(x, Word.cmp(p, t, Word.zero(p)), h),
            ht => Fuel.zero_to_nat(p, t, ht))

def Fuel.go_eq_iter(~S: Data, ~step: S -> Maybe<&2, S>, q: Nat, w: Word(q), +z: Bool, hz: {z == Sd.Word.is_zero(q, w) : Bool}, r: Inc.FuelResult<S>) ->
  {Inc.Fuel.advance.go(~S, ~step, q, w, z, r) == Fuel.iter(~S, ~step, Word.to_nat(q, w), r) : Inc.FuelResult<S>}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          match z:
            case True{}:
              %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), 0n, Fuel.zero_to_nat(1n+p, WCon{b, t}, Equal.sym(Bool, True{}, Sd.Word.is_zero(1n+p, WCon{b, t}), hz))) :
                {r == Fuel.iter(~S, ~step, _, r) : Inc.FuelResult<S>}
              {==}
            case False{}:
              match r:
                case Inc.FuelResult{+s, Inc.FuelStatus.fixpoint{}, +l}:
                  Equal.sym(Inc.FuelResult<S>,
                    Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}),
                    Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
                    Fuel.iter_fix(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), s, l))
                case Inc.FuelResult{+s, Inc.FuelStatus.out_of_fuel{}, +l}:
                  +r0 = {Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, l} : Inc.FuelResult<S>}
                  +r1 = {Inc.Fuel.advance.bit(~S, ~step, b, r0) : Inc.FuelResult<S>}
                  +r2 = {Inc.Fuel.advance.go(~S, ~step, p, t, Sd.Word.is_zero(p, t), r1) : Inc.FuelResult<S>}
                  +nt = Word.to_nat(p, t)
                  +nb = Fuel.bit_nat(b)
                  %Equal.sym(Inc.FuelResult<S>,
                    Inc.Fuel.advance.go(~S, ~step, p, t, Sd.Word.is_zero(p, t), r2),
                    Fuel.iter(~S, ~step, nt, r2),
                    Fuel.go_eq_iter(~S, ~step, p, t, Sd.Word.is_zero(p, t), {==}, r2)) :
                    {_ == Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), r0) : Inc.FuelResult<S>}
                  %Equal.sym(Inc.FuelResult<S>, r2, Fuel.iter(~S, ~step, nt, r1),
                    Fuel.go_eq_iter(~S, ~step, p, t, Sd.Word.is_zero(p, t), {==}, r1)) :
                    {Fuel.iter(~S, ~step, nt, _) == Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), r0) : Inc.FuelResult<S>}
                  %Equal.sym(Inc.FuelResult<S>, r1, Fuel.iter(~S, ~step, nb, r0),
                    Fuel.bit_eq_iter(~S, ~step, b, r0)) :
                    {Fuel.iter(~S, ~step, nt, Fuel.iter(~S, ~step, nt, _)) == Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), r0) : Inc.FuelResult<S>}
                  %Equal.sym(Inc.FuelResult<S>,
                    Fuel.iter(~S, ~step, nt, Fuel.iter(~S, ~step, nb, r0)),
                    Fuel.iter(~S, ~step, Nat.add(nb, nt), r0),
                    Fuel.iter_add(~S, ~step, nb, nt, r0)) :
                    {Fuel.iter(~S, ~step, nt, _) == Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), r0) : Inc.FuelResult<S>}
                  %Equal.sym(Inc.FuelResult<S>,
                    Fuel.iter(~S, ~step, nt, Fuel.iter(~S, ~step, Nat.add(nb, nt), r0)),
                    Fuel.iter(~S, ~step, Nat.add(Nat.add(nb, nt), nt), r0),
                    Fuel.iter_add(~S, ~step, Nat.add(nb, nt), nt, r0)) :
                    {_ == Fuel.iter(~S, ~step, Word.to_nat(1n+p, WCon{b, t}), r0) : Inc.FuelResult<S>}
                  %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), Nat.add(nb, Nat.add(nt, nt)),
                    Fuel.wcon_to_nat(p, b, t)) :
                    {Fuel.iter(~S, ~step, Nat.add(Nat.add(nb, nt), nt), r0) == Fuel.iter(~S, ~step, _, r0) : Inc.FuelResult<S>}
                  Equal.cong(Nat, Inc.FuelResult<S>, k => Fuel.iter(~S, ~step, k, r0),
                    Nat.add(Nat.add(nb, nt), nt), Nat.add(nb, Nat.add(nt, nt)), Fuel.add_bit_assoc(b, nt))

def Fuel.advance_eq_iter(~S: Data, ~step: S -> Maybe<&2, S>, +f: U32, s: S) ->
  {Inc.Fuel.advance(~S, ~step, f, s) ==
    Fuel.iter(~S, ~step, U32.to_nat(f), Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, f}) : Inc.FuelResult<S>}:
  match f:
    case U32{+w}:
      Fuel.go_eq_iter(~S, ~step, 32n, w, Sd.Word.is_zero(32n, w), {==},
        Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, U32{w}})

# Word comparison & Word.dec arithmetic
# -------------------------------------

def Fuel.tn(b: Bool, n: Nat) -> Nat:
  match b:
    case False{}:
      Nat.double(n)
    case True{}:
      1n+Nat.double(n)

def Fuel.tn_eq(+p: Nat, b: Bool, +t: Word(p)) -> {Word.to_nat(1n+p, WCon{b, t}) == Fuel.tn(b, Word.to_nat(p, t)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def Fuel.cmp_tn(x: Bool, y: Bool, A: Nat, D: Nat) -> {Nat.cmp(Fuel.tn(x, A), Fuel.tn(y, D)) == Word.cmp.fin(x, y, Nat.cmp(A, D)) : Cmp}:
  match x y A D:
    case True{} True{} 0n 0n:
      {==}
    case True{} True{} 0n 1n+_:
      {==}
    case True{} True{} 1n+_ 0n:
      {==}
    case True{} True{} 1n+(+a) 1n+(+d):
      Fuel.cmp_tn(True{}, True{}, a, d)
    case True{} False{} 0n 0n:
      {==}
    case True{} False{} 0n 1n+_:
      {==}
    case True{} False{} 1n+_ 0n:
      {==}
    case True{} False{} 1n+(+a) 1n+(+d):
      Fuel.cmp_tn(True{}, False{}, a, d)
    case False{} True{} 0n 0n:
      {==}
    case False{} True{} 0n 1n+_:
      {==}
    case False{} True{} 1n+_ 0n:
      {==}
    case False{} True{} 1n+(+a) 1n+(+d):
      Fuel.cmp_tn(False{}, True{}, a, d)
    case False{} False{} 0n 0n:
      {==}
    case False{} False{} 0n 1n+_:
      {==}
    case False{} False{} 1n+_ 0n:
      {==}
    case False{} False{} 1n+(+a) 1n+(+d):
      Fuel.cmp_tn(False{}, False{}, a, d)

def Fuel.cmp_nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), Fuel.tn(x, Word.to_nat(p, at)), Fuel.tn_eq(p, x, at)) :
            {Nat.cmp(_, Word.to_nat(1n+p, WCon{y, bt})) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), Fuel.tn(y, Word.to_nat(p, bt)), Fuel.tn_eq(p, y, bt)) :
            {Nat.cmp(Fuel.tn(x, Word.to_nat(p, at)), _) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
          %Fuel.cmp_nat(p, at, bt) : {Nat.cmp(Fuel.tn(x, Word.to_nat(p, at)), Fuel.tn(y, Word.to_nat(p, bt))) == Word.cmp.fin(x, y, _) : Cmp}
          Fuel.cmp_tn(x, y, Word.to_nat(p, at), Word.to_nat(p, bt))

def Fuel.nat_is_le_eq_cmp(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Cmp.is_le(Nat.cmp(a, b)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      Fuel.nat_is_le_eq_cmp(ap, bp)

def Fuel.dec_to_nat.even(+p: Nat, +t: Word(p), +m: Nat, hm: {Word.to_nat(p, t) == m : Nat}, +k: Nat, h: {Nat.double(m) == 1n+k : Nat},
  ih: @+k2: Nat -> {Word.to_nat(p, t) == 1n+k2 : Nat} -> {Word.to_nat(p, Inc.Word.dec(p, t)) == k2 : Nat}) ->
  {1n+Nat.double(Word.to_nat(p, Inc.Word.dec(p, t))) == k : Nat}:
  match m:
    case 0n:
      Fuel.zero_ne_succ({1n+Nat.double(Word.to_nat(p, Inc.Word.dec(p, t))) == k : Nat}, k, h)
    case 1n+(+mp):
      %Equal.sym(Nat, Word.to_nat(p, Inc.Word.dec(p, t)), mp, ih(mp, hm)) : {1n+Nat.double(_) == k : Nat}
      Fuel.succ_inj(1n+Nat.double(mp), k, h)

def Fuel.dec_to_nat(q: Nat, w: Word(q), +k: Nat, h: {Word.to_nat(q, w) == 1n+k : Nat}) ->
  {Word.to_nat(q, Inc.Word.dec(q, w)) == k : Nat}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          Fuel.zero_ne_succ({0n == k : Nat}, k, h)
    case 1n+(+p):
      match w:
        case WCon{True{}, +t}:
          Fuel.succ_inj(Nat.double(Word.to_nat(p, t)), k, h)
        case WCon{False{}, +t}:
          Fuel.dec_to_nat.even(p, t, Word.to_nat(p, t), {==}, k, h, +k2 => h2 => Fuel.dec_to_nat(p, t, k2, h2))

def Fuel.u32_dec_to_nat(+l: U32, +k: Nat, h: {U32.to_nat(l) == 1n+k : Nat}) -> {U32.to_nat(Inc.U32.dec(l)) == k : Nat}:
  match l:
    case U32{w}:
      Fuel.dec_to_nat(32n, w, k, h)

# Law 2: fuel_advance_bounds_left
# -------------------------------

def Fuel.iter_bounds_step(~S: Data, ~step: S -> Maybe<&2, S>, +m: Nat, +s: S, +l: U32,
  +hl: {U32.to_nat(l) == 1n+Fuel.pred(U32.to_nat(l)) : Nat},
  +hm: {Nat.is_le(m, Fuel.pred(U32.to_nat(l))) == True{} : Bool},
  next: Maybe<&2, S>,
  ih: @+s2: S -> @+st2: Inc.FuelStatus -> @+l2: U32 -> {Nat.is_le(m, U32.to_nat(l2)) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, st2, l2}))), U32.to_nat(l2)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.Fuel.step_one.of(S, next, s, l)))), U32.to_nat(l)) == True{} : Bool}:
  match next:
    case None{}:
      %Equal.sym(Inc.FuelResult<S>,
        Fuel.iter(~S, ~step, m, Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}),
        Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
        Fuel.iter_fix(~S, ~step, m, s, l)) :
        {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, _)), U32.to_nat(l)) == True{} : Bool}
      Fuel.nat_le_refl(U32.to_nat(l))
    case Some{+s2}:
      +l2 = Inc.U32.dec(l)
      +edec = Fuel.u32_dec_to_nat(l, Fuel.pred(U32.to_nat(l)), hl)
      +hm2 = {(%Equal.sym(Nat, U32.to_nat(l2), Fuel.pred(U32.to_nat(l)), edec) : {Nat.is_le(m, _) == True{} : Bool}; hm) : {Nat.is_le(m, U32.to_nat(l2)) == True{} : Bool}}
      +hih = ih(s2, Inc.FuelStatus.out_of_fuel{}, l2, hm2)
      +hih2 = {(%edec :
        {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, l2}))), _) == True{} : Bool}; hih) :
        {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, l2}))), Fuel.pred(U32.to_nat(l))) == True{} : Bool}}
      %Equal.sym(Nat, U32.to_nat(l), 1n+Fuel.pred(U32.to_nat(l)), hl) :
        {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, l2}))), _) == True{} : Bool}
      Fuel.nat_le_succ(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, l2}))),
        Fuel.pred(U32.to_nat(l)), hih2)

def Fuel.iter_bounds_of(~S: Data, ~step: S -> Maybe<&2, S>, +m: Nat, +s: S, +l: U32,
  pr: Pair({U32.to_nat(l) == 1n+Fuel.pred(U32.to_nat(l)) : Nat}, {Nat.is_le(m, Fuel.pred(U32.to_nat(l))) == True{} : Bool}),
  ih: @+s2: S -> @+st2: Inc.FuelStatus -> @+l2: U32 -> {Nat.is_le(m, U32.to_nat(l2)) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, st2, l2}))), U32.to_nat(l2)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, m, Inc.Fuel.step_one.of(S, step(s), s, l)))), U32.to_nat(l)) == True{} : Bool}:
  match pr:
    case Tuple{hl, hm}:
      Fuel.iter_bounds_step(~S, ~step, m, s, l, hl, hm, step(s), ih)

def Fuel.iter_bounds_left(~S: Data, ~step: S -> Maybe<&2, S>, n: Nat, +s: S, st: Inc.FuelStatus, +l: U32,
  hn: {Nat.is_le(n, U32.to_nat(l)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, Fuel.iter(~S, ~step, n, Inc.FuelResult{s, st, l}))), U32.to_nat(l)) == True{} : Bool}:
  match n:
    case 0n:
      Fuel.nat_le_refl(U32.to_nat(l))
    case 1n+(+m):
      match st:
        case Inc.FuelStatus.fixpoint{}:
          %Equal.sym(Inc.FuelResult<S>,
            Fuel.iter(~S, ~step, m, Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}),
            Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
            Fuel.iter_fix(~S, ~step, m, s, l)) :
            {Nat.is_le(U32.to_nat(Inc.Fuel.left(S, _)), U32.to_nat(l)) == True{} : Bool}
          Fuel.nat_le_refl(U32.to_nat(l))
        case Inc.FuelStatus.out_of_fuel{}:
          Fuel.iter_bounds_of(~S, ~step, m, s, l, Fuel.nat_le_succ_pred(m, U32.to_nat(l), hn),
            +s2 => +st2 => +l2 => h2 => Fuel.iter_bounds_left(~S, ~step, m, s2, st2, l2, h2))

def Fuel.u32_le_of_nat(+a: U32, +b: U32, h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  match a b:
    case U32{+aw} U32{+bw}:
      %Fuel.cmp_nat(32n, aw, bw) : {Cmp.is_le(_) == True{} : Bool}
      %Fuel.nat_is_le_eq_cmp(Word.to_nat(32n, aw), Word.to_nat(32n, bw)) : {_ == True{} : Bool}
      h

def Fuel.advance_bounds_left(~S: Data, ~step: S -> Maybe<&2, S>, +f: U32, +s: S) ->
  {U32.is_le(Inc.Fuel.left(S, Inc.Fuel.advance(~S, ~step, f, s)), f) == True{} : Bool}:
  %Equal.sym(Inc.FuelResult<S>,
    Inc.Fuel.advance(~S, ~step, f, s),
    Fuel.iter(~S, ~step, U32.to_nat(f), Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, f}),
    Fuel.advance_eq_iter(~S, ~step, f, s)) :
    {U32.is_le(Inc.Fuel.left(S, _), f) == True{} : Bool}
  Fuel.u32_le_of_nat(
    Inc.Fuel.left(S, Fuel.iter(~S, ~step, U32.to_nat(f), Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, f})),
    f,
    Fuel.iter_bounds_left(~S, ~step, U32.to_nat(f), s, Inc.FuelStatus.out_of_fuel{}, f, Fuel.nat_le_refl(U32.to_nat(f))))

# Law 1: fuel_advance_resumable
# -----------------------------

def Fuel.dec_inc(q: Nat, w: Word(q)) -> {Inc.Word.dec(q, Word.inc(q, w)) == w : Word(q)}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, t}:
          {==}
        case WCon{True{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Inc.Word.dec(p, Word.inc(p, t)), t, Fuel.dec_inc(p, t))

def Fuel.inc_dec(q: Nat, w: Word(q)) -> {Word.inc(q, Inc.Word.dec(q, w)) == w : Word(q)}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, t}:
          {==}
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.inc(p, Inc.Word.dec(p, t)), t, Fuel.inc_dec(p, t))

def Fuel.adc_inc(q: Nat, a: Word(q), b: Word(q)) ->
  {Word.adc(q, a, b, False{}, True{}) == Word.inc(q, Word.adc(q, a, b, False{}, False{})) : Word(q)}:
  match q:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
            Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), Fuel.adc_inc(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
            Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), Fuel.adc_inc(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          {==}

def Fuel.dec_adc(q: Nat, a: Word(q), b: Word(q)) ->
  {Inc.Word.dec(q, Word.adc(q, a, b, False{}, False{})) == Word.adc(q, Inc.Word.dec(q, a), b, False{}, False{}) : Word(q)}:
  match q:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{True{}, at} WCon{False{}, bt}:
          {==}
        case WCon{True{}, +at} WCon{True{}, +bt}:
          %Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
            Fuel.adc_inc(p, at, bt)) :
            {WCon{True{}, Inc.Word.dec(p, _)} == WCon{True{}, Word.adc(p, at, bt, False{}, False{})} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x},
            Inc.Word.dec(p, Word.inc(p, Word.adc(p, at, bt, False{}, False{}))),
            Word.adc(p, at, bt, False{}, False{}),
            Fuel.dec_inc(p, Word.adc(p, at, bt, False{}, False{})))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          %Equal.sym(Word(p), Word.adc(p, Inc.Word.dec(p, at), bt, False{}, True{}),
            Word.inc(p, Word.adc(p, Inc.Word.dec(p, at), bt, False{}, False{})),
            Fuel.adc_inc(p, Inc.Word.dec(p, at), bt)) :
            {WCon{False{}, Word.adc(p, at, bt, False{}, False{})} == WCon{False{}, _} : Word(1n+p)}
          %Fuel.dec_adc(p, at, bt) :
            {WCon{False{}, Word.adc(p, at, bt, False{}, False{})} == WCon{False{}, Word.inc(p, _)} : Word(1n+p)}
          Equal.sym(Word(1n+p),
            WCon{False{}, Word.inc(p, Inc.Word.dec(p, Word.adc(p, at, bt, False{}, False{})))},
            WCon{False{}, Word.adc(p, at, bt, False{}, False{})},
            Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x},
              Word.inc(p, Inc.Word.dec(p, Word.adc(p, at, bt, False{}, False{}))),
              Word.adc(p, at, bt, False{}, False{}),
              Fuel.inc_dec(p, Word.adc(p, at, bt, False{}, False{}))))
        case WCon{False{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x},
            Inc.Word.dec(p, Word.adc(p, at, bt, False{}, False{})),
            Word.adc(p, Inc.Word.dec(p, at), bt, False{}, False{}),
            Fuel.dec_adc(p, at, bt))

def Fuel.u32_dec_add(a: U32, b: U32) -> {Inc.U32.dec(U32.add(a, b)) == U32.add(Inc.U32.dec(a), b) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Inc.Word.dec(32n, Word.adc(32n, aw, bw, False{}, False{})),
        Word.adc(32n, Inc.Word.dec(32n, aw), bw, False{}, False{}),
        Fuel.dec_adc(32n, aw, bw))

def Fuel.add_zero_l(q: Nat, b: Word(q)) -> {Word.adc(q, Word.zero(q), b, False{}, False{}) == b : Word(q)}:
  match q:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+(+p):
      match b:
        case WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, Word.zero(p), bt, False{}, False{}), bt, Fuel.add_zero_l(p, bt))
        case WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, Word.zero(p), bt, False{}, False{}), bt, Fuel.add_zero_l(p, bt))

def Fuel.u32_add_zero(b: U32) -> {U32.add(U32{Word.zero(32n)}, b) == b : U32}:
  match b:
    case U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, Word.zero(32n), bw, False{}, False{}), bw, Fuel.add_zero_l(32n, bw))

# Shifting left by +k commutes with Fuel.iter unconditionally
def Fuel.add_left(-S: Data, k: U32, r: Inc.FuelResult<S>) -> Inc.FuelResult<S>:
  match r:
    case Inc.FuelResult{s, st, l}:
      Inc.FuelResult{s, st, U32.add(l, k)}

def Fuel.step_shift.of(-S: Data, +k: U32, next: Maybe<&2, S>, +s: S, +l: U32) ->
  {Inc.Fuel.step_one.of(S, next, s, U32.add(l, k)) == Fuel.add_left(S, k, Inc.Fuel.step_one.of(S, next, s, l)) : Inc.FuelResult<S>}:
  match next:
    case None{}:
      {==}
    case Some{+s2}:
      Equal.cong(U32, Inc.FuelResult<S>, u => Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, u},
        Inc.U32.dec(U32.add(l, k)), U32.add(Inc.U32.dec(l), k), Fuel.u32_dec_add(l, k))

def Fuel.step_shift(~S: Data, ~step: S -> Maybe<&2, S>, +k: U32, r: Inc.FuelResult<S>) ->
  {Inc.Fuel.step_one(~S, ~step, Fuel.add_left(S, k, r)) == Fuel.add_left(S, k, Inc.Fuel.step_one(~S, ~step, r)) : Inc.FuelResult<S>}:
  match r:
    case Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}:
      {==}
    case Inc.FuelResult{+s, Inc.FuelStatus.out_of_fuel{}, +l}:
      Fuel.step_shift.of(S, k, step(s), s, l)

def Fuel.iter_shift(~S: Data, ~step: S -> Maybe<&2, S>, n: Nat, +k: U32, +r: Inc.FuelResult<S>) ->
  {Fuel.iter(~S, ~step, n, Fuel.add_left(S, k, r)) == Fuel.add_left(S, k, Fuel.iter(~S, ~step, n, r)) : Inc.FuelResult<S>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(Inc.FuelResult<S>,
        Inc.Fuel.step_one(~S, ~step, Fuel.add_left(S, k, r)),
        Fuel.add_left(S, k, Inc.Fuel.step_one(~S, ~step, r)),
        Fuel.step_shift(~S, ~step, k, r)) :
        {Fuel.iter(~S, ~step, m, _) == Fuel.add_left(S, k, Fuel.iter(~S, ~step, m, Inc.Fuel.step_one(~S, ~step, r))) : Inc.FuelResult<S>}
      Fuel.iter_shift(~S, ~step, m, k, Inc.Fuel.step_one(~S, ~step, r))

# If Fuel.iter(to_nat(l), {s, out_of_fuel, l}) ends still out_of_fuel, then left == 0
def Fuel.double_zero(n: Nat, h: {Nat.double(n) == 0n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      Fuel.zero_ne_succ({1n+m == 0n : Nat}, 1n+Nat.double(m), Equal.sym(Nat, 2n+Nat.double(m), 0n, h))

def Fuel.to_nat_zero_word(q: Nat, w: Word(q), h: {Word.to_nat(q, w) == 0n : Nat}) -> {w == Word.zero(q) : Word(q)}:
  match q:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{True{}, +t}:
          Fuel.zero_ne_succ({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, Nat.double(Word.to_nat(p, t)),
            Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, t)), 0n, h))
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, t, Word.zero(p),
            Fuel.to_nat_zero_word(p, t, Fuel.double_zero(Word.to_nat(p, t), h)))

def Fuel.u32_to_nat_zero(u: U32, h: {U32.to_nat(u) == 0n : Nat}) -> {u == U32{Word.zero(32n)} : U32}:
  match u:
    case U32{w}:
      Equal.cong(Word(32n), U32, x => U32{x}, w, Word.zero(32n), Fuel.to_nat_zero_word(32n, w, h))

def Fuel.status_fix_ty(st: Inc.FuelStatus) -> Type:
  match st:
    case Inc.FuelStatus.fixpoint{}:
      Unit
    case Inc.FuelStatus.out_of_fuel{}:
      Empty

def Fuel.status_fix_ne_out(-A: Type, h: {Inc.FuelStatus.fixpoint{} == Inc.FuelStatus.out_of_fuel{} : Inc.FuelStatus}) -> A:
  Empty.absurd(A, {(%h : Fuel.status_fix_ty(_); Unit{}) : Empty})

def Fuel.res_status(-S: Data, r: Inc.FuelResult<S>) -> Inc.FuelStatus:
  match r:
    case Inc.FuelResult{_, st, _}:
      st

def Fuel.iter_out_zero.step(~S: Data, ~step: S -> Maybe<&2, S>, +m: Nat, +s: S, +l: U32,
  +hl: {U32.to_nat(l) == 1n+m : Nat}, next: Maybe<&2, S>, +s1: S, +l1: U32,
  h: {Fuel.iter(~S, ~step, m, Inc.Fuel.step_one.of(S, next, s, l)) == Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1} : Inc.FuelResult<S>},
  ih: @+s2: S -> @+l2: U32 -> {U32.to_nat(l2) == m : Nat} ->
    {Fuel.iter(~S, ~step, m, Inc.FuelResult{s2, Inc.FuelStatus.out_of_fuel{}, l2}) == Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1} : Inc.FuelResult<S>} ->
    {l1 == U32{Word.zero(32n)} : U32}) ->
  {l1 == U32{Word.zero(32n)} : U32}:
  match next:
    case None{}:
      +hfix = Equal.trans(Inc.FuelResult<S>,
        Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
        Fuel.iter(~S, ~step, m, Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}),
        Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1},
        Equal.sym(Inc.FuelResult<S>,
          Fuel.iter(~S, ~step, m, Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l}),
          Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
          Fuel.iter_fix(~S, ~step, m, s, l)),
        h)
      Fuel.status_fix_ne_out({l1 == U32{Word.zero(32n)} : U32},
        Equal.cong(Inc.FuelResult<S>, Inc.FuelStatus, Fuel.res_status(S),
          Inc.FuelResult{s, Inc.FuelStatus.fixpoint{}, l},
          Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1}, hfix))
    case Some{+s2}:
      ih(s2, Inc.U32.dec(l), Fuel.u32_dec_to_nat(l, m, hl), h)

def Fuel.iter_out_zero(~S: Data, ~step: S -> Maybe<&2, S>, n: Nat, +s: S, +l: U32,
  hn: {U32.to_nat(l) == n : Nat}, +s1: S, +l1: U32,
  h: {Fuel.iter(~S, ~step, n, Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, l}) == Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1} : Inc.FuelResult<S>}) ->
  {l1 == U32{Word.zero(32n)} : U32}:
  match n:
    case 0n:
      +el = Equal.cong(Inc.FuelResult<S>, U32, Inc.Fuel.left(S),
        Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, l},
        Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, l1}, h)
      Equal.trans(U32, l1, l, U32{Word.zero(32n)}, Equal.sym(U32, l, l1, el), Fuel.u32_to_nat_zero(l, hn))
    case 1n+(+m):
      Fuel.iter_out_zero.step(~S, ~step, m, s, l, hn, step(s), s1, l1, h,
        +s2 => +l2 => h2 => h3 => Fuel.iter_out_zero(~S, ~step, m, s2, l2, h2, s1, l1, h3))

# No-wrap U32 addition equals Nat addition: U32.is_le(a, a+b) == True -> to_nat(a+b) == to_nat(a) + to_nat(b)
def Fuel.pow2(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Fuel.pow2(p))

def Fuel.carry(x: Bool, y: Bool, c: Bool) -> Bool:
  match x y c:
    case True{} True{} _:
      True{}
    case True{} False{} True{}:
      True{}
    case False{} True{} True{}:
      True{}
    case _ _ _:
      False{}

def Fuel.cout(n: Nat, a: Word(n), b: Word(n), c: Bool) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          Fuel.cout(p, at, bt, Fuel.carry(x, y, c))

def Fuel.if_pow(c: Bool, p: Nat) -> Nat:
  match c:
    case False{}:
      0n
    case True{}:
      p

def Fuel.add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(ap, 0n), ap, Fuel.add_zero_r(ap))

def Fuel.add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(ap, b), c), Nat.add(ap, Nat.add(b, c)), Fuel.add_assoc(ap, b, c))

def Fuel.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, Fuel.add_zero_r(b))
    case 1n+(+ap):
      %Equal.sym(Nat, Nat.add(b, 1n+ap), 1n+Nat.add(b, ap), Fuel.add_succ(b, ap)) :
        {1n+Nat.add(ap, b) == _ : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(ap, b), Nat.add(b, ap), Fuel.add_comm(ap, b))

def Fuel.double_if_pow(c: Bool, p: Nat) -> {Nat.double(Fuel.if_pow(c, p)) == Fuel.if_pow(c, Nat.double(p)) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def Fuel.adc_step(x: Bool, y: Bool, c: Bool, +A: Nat, +D: Nat) ->
  {Nat.add(Fuel.tn(Bool.xor(Bool.xor(x, y), c), Nat.add(Fuel.bit_nat(Fuel.carry(x, y, c)), Nat.add(A, D))), 0n) ==
    Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), Fuel.tn(y, D))) : Nat}:
  match x y c:
    case False{} False{} False{}:
      %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(A, D)), 0n), Nat.double(Nat.add(A, D)), Fuel.add_zero_r(Nat.double(Nat.add(A, D)))) :
        {_ == Nat.add(Nat.double(A), Nat.double(D)) : Nat}
      Fuel.double_add(A, D)
    case False{} False{} True{}:
      %Equal.sym(Nat, Nat.add(1n+Nat.double(Nat.add(A, D)), 0n), 1n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(1n+Nat.double(Nat.add(A, D)))) :
        {_ == 1n+Nat.add(Nat.double(A), Nat.double(D)) : Nat}
      Equal.cong(Nat, Nat, u => 1n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case False{} True{} False{}:
      %Equal.sym(Nat, Nat.add(1n+Nat.double(Nat.add(A, D)), 0n), 1n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(1n+Nat.double(Nat.add(A, D)))) :
        {_ == Nat.add(Nat.double(A), 1n+Nat.double(D)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), Fuel.add_succ(Nat.double(A), Nat.double(D))) :
        {1n+Nat.double(Nat.add(A, D)) == _ : Nat}
      Equal.cong(Nat, Nat, u => 1n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case False{} True{} True{}:
      %Equal.sym(Nat, Nat.add(2n+Nat.double(Nat.add(A, D)), 0n), 2n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(2n+Nat.double(Nat.add(A, D)))) :
        {_ == 1n+Nat.add(Nat.double(A), 1n+Nat.double(D)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), Fuel.add_succ(Nat.double(A), Nat.double(D))) :
        {2n+Nat.double(Nat.add(A, D)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, u => 2n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case True{} False{} False{}:
      %Equal.sym(Nat, Nat.add(1n+Nat.double(Nat.add(A, D)), 0n), 1n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(1n+Nat.double(Nat.add(A, D)))) :
        {_ == 1n+Nat.add(Nat.double(A), Nat.double(D)) : Nat}
      Equal.cong(Nat, Nat, u => 1n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case True{} False{} True{}:
      %Equal.sym(Nat, Nat.add(2n+Nat.double(Nat.add(A, D)), 0n), 2n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(2n+Nat.double(Nat.add(A, D)))) :
        {_ == 2n+Nat.add(Nat.double(A), Nat.double(D)) : Nat}
      Equal.cong(Nat, Nat, u => 2n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case True{} True{} False{}:
      %Equal.sym(Nat, Nat.add(2n+Nat.double(Nat.add(A, D)), 0n), 2n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(2n+Nat.double(Nat.add(A, D)))) :
        {_ == 1n+Nat.add(Nat.double(A), 1n+Nat.double(D)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), Fuel.add_succ(Nat.double(A), Nat.double(D))) :
        {2n+Nat.double(Nat.add(A, D)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, u => 2n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))
    case True{} True{} True{}:
      %Equal.sym(Nat, Nat.add(3n+Nat.double(Nat.add(A, D)), 0n), 3n+Nat.double(Nat.add(A, D)), Fuel.add_zero_r(3n+Nat.double(Nat.add(A, D)))) :
        {_ == 2n+Nat.add(Nat.double(A), 1n+Nat.double(D)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), Fuel.add_succ(Nat.double(A), Nat.double(D))) :
        {3n+Nat.double(Nat.add(A, D)) == 2n+_ : Nat}
      Equal.cong(Nat, Nat, u => 3n+u, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), Fuel.double_add(A, D))

def Fuel.adc_con_eq(+p: Nat, x: Bool, y: Bool, c: Bool, +at: Word(p), +bt: Word(p)) ->
  {Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c) ==
    WCon{Bool.xor(Bool.xor(x, y), c), Word.adc(p, at, bt, False{}, Fuel.carry(x, y, c))} : Word(1n+p)}:
  match x y c:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def Fuel.tn_add(s: Bool, a: Nat, +b: Nat) -> {Fuel.tn(s, Nat.add(a, b)) == Nat.add(Fuel.tn(s, a), Nat.double(b)) : Nat}:
  match s:
    case False{}:
      Fuel.double_add(a, b)
    case True{}:
      Equal.cong(Nat, Nat, u => 1n+u, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Fuel.double_add(a, b))

def Fuel.adc_val(n: Nat, a: Word(n), b: Word(n), +c: Bool) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), Fuel.if_pow(Fuel.cout(n, a, b, c), Fuel.pow2(n))) ==
    Nat.add(Fuel.bit_nat(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          match c:
            case False{}:
              {==}
            case True{}:
              {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = Bool.xor(Bool.xor(x, y), c)
          +k = Fuel.carry(x, y, c)
          +R = Word.adc(p, at, bt, False{}, k)
          +co = Fuel.cout(p, at, bt, k)
          +A = Word.to_nat(p, at)
          +D = Word.to_nat(p, bt)
          +P = Fuel.pow2(p)
          %Equal.sym(Word(1n+p), Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c), WCon{s, R}, Fuel.adc_con_eq(p, x, y, c, at, bt)) :
            {Nat.add(Word.to_nat(1n+p, _), Fuel.if_pow(co, Nat.double(P))) ==
              Nat.add(Fuel.bit_nat(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{s, R}), Fuel.tn(s, Word.to_nat(p, R)), Fuel.tn_eq(p, s, R)) :
            {Nat.add(_, Fuel.if_pow(co, Nat.double(P))) ==
              Nat.add(Fuel.bit_nat(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), Fuel.tn(x, A), Fuel.tn_eq(p, x, at)) :
            {Nat.add(Fuel.tn(s, Word.to_nat(p, R)), Fuel.if_pow(co, Nat.double(P))) ==
              Nat.add(Fuel.bit_nat(c), Nat.add(_, Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), Fuel.tn(y, D), Fuel.tn_eq(p, y, bt)) :
            {Nat.add(Fuel.tn(s, Word.to_nat(p, R)), Fuel.if_pow(co, Nat.double(P))) ==
              Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), _)) : Nat}
          %Fuel.double_if_pow(co, P) :
            {Nat.add(Fuel.tn(s, Word.to_nat(p, R)), _) ==
              Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), Fuel.tn(y, D))) : Nat}
          %Fuel.tn_add(s, Word.to_nat(p, R), Fuel.if_pow(co, P)) :
            {_ == Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), Fuel.tn(y, D))) : Nat}
          %Equal.sym(Nat, Nat.add(Word.to_nat(p, R), Fuel.if_pow(co, P)), Nat.add(Fuel.bit_nat(k), Nat.add(A, D)),
            Fuel.adc_val(p, at, bt, k)) :
            {Fuel.tn(s, _) == Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), Fuel.tn(y, D))) : Nat}
          %Fuel.add_zero_r(Fuel.tn(s, Nat.add(Fuel.bit_nat(k), Nat.add(A, D)))) :
            {_ == Nat.add(Fuel.bit_nat(c), Nat.add(Fuel.tn(x, A), Fuel.tn(y, D))) : Nat}
          Fuel.adc_step(x, y, c, A, D)

def Fuel.nat_le_double_t(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_le(2n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case _ 0n:
      Fuel.ft({Nat.is_le(2n+Nat.double(a), 0n) == True{} : Bool}, h)
    case 0n 1n+bp:
      Fuel.nat_le_0(Nat.double(bp))
    case 1n+ap 1n+bp:
      Fuel.nat_le_double_t(ap, bp, h)

def Fuel.nat_le_double_f(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case _ 0n:
      Fuel.ft({Nat.is_le(1n+Nat.double(a), 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+ap 1n+bp:
      Fuel.nat_le_double_f(ap, bp, h)

def Fuel.word_lt_pow2(n: Nat, w: Word(n)) -> {Nat.is_le(1n+Word.to_nat(n, w), Fuel.pow2(n)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          Fuel.nat_le_double_f(Word.to_nat(p, t), Fuel.pow2(p), Fuel.word_lt_pow2(p, t))
        case WCon{True{}, +t}:
          Fuel.nat_le_double_t(Word.to_nat(p, t), Fuel.pow2(p), Fuel.word_lt_pow2(p, t))

def Fuel.nat_le_add_cancel_l(k: Nat, a: Nat, b: Nat, h: {Nat.is_le(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+kp:
      Fuel.nat_le_add_cancel_l(kp, a, b, h)

def Fuel.nat_le_add_l(k: Nat, a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+kp:
      Fuel.nat_le_add_l(kp, a, b, h)

def Fuel.nat_le_trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ c2:
      Fuel.nat_le_0(c2)
    case 1n+ap 0n _:
      Fuel.ft({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+ap 1n+bp 0n:
      Fuel.ft({Nat.is_le(1n+ap, 0n) == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      Fuel.nat_le_trans(ap, bp, cp, h1, h2)

def Fuel.nat_not_succ_le(a: Nat, h: {Nat.is_le(1n+a, a) == True{} : Bool}) -> Empty:
  match a:
    case 0n:
      Fuel.ft(Empty, h)
    case 1n+ap:
      Fuel.nat_not_succ_le(ap, h)

def Fuel.cout_false_of_le.go(co: Bool, +A: Nat, +D: Nat, +S: Nat, +P: Nat,
  hle: {Nat.is_le(A, S) == True{} : Bool},
  hlt: {Nat.is_le(1n+D, P) == True{} : Bool},
  ev: {Nat.add(S, Fuel.if_pow(co, P)) == Nat.add(A, D) : Nat}) ->
  {S == Nat.add(A, D) : Nat}:
  match co:
    case False{}:
      %Fuel.add_zero_r(S) : {_ == Nat.add(A, D) : Nat}
      ev
    case True{}:
      +h1 = Fuel.nat_le_add_l(A, 1n+D, P, hlt)
      +h1b = {(%Fuel.add_succ(A, D) :
        {Nat.is_le(_, Nat.add(A, P)) == True{} : Bool}; h1) :
        {Nat.is_le(1n+Nat.add(A, D), Nat.add(A, P)) == True{} : Bool}}
      +h1c = {(%Equal.sym(Nat, Nat.add(S, P), Nat.add(A, D), ev) :
        {Nat.is_le(1n+_, Nat.add(A, P)) == True{} : Bool}; h1b) :
        {Nat.is_le(1n+Nat.add(S, P), Nat.add(A, P)) == True{} : Bool}}
      +h2 = Fuel.nat_le_add_l(P, A, S, hle)
      +h2b = {(%Fuel.add_comm(P, A) :
        {Nat.is_le(_, Nat.add(P, S)) == True{} : Bool}; h2) :
        {Nat.is_le(Nat.add(A, P), Nat.add(P, S)) == True{} : Bool}}
      +h2c = {(%Fuel.add_comm(P, S) :
        {Nat.is_le(Nat.add(A, P), _) == True{} : Bool}; h2b) :
        {Nat.is_le(Nat.add(A, P), Nat.add(S, P)) == True{} : Bool}}
      Empty.absurd({S == Nat.add(A, D) : Nat},
        Fuel.nat_not_succ_le(Nat.add(S, P), Fuel.nat_le_trans(1n+Nat.add(S, P), Nat.add(A, P), Nat.add(S, P), h1c, h2c)))

def Fuel.cout_false_of_le(+n: Nat, +a: Word(n), +b: Word(n),
  +hle: {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, Word.add(n, a, b))) == True{} : Bool},
  +co: Bool, hco: {Fuel.cout(n, a, b, False{}) == co : Bool}) ->
  {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  +A = Word.to_nat(n, a)
  +D = Word.to_nat(n, b)
  +S = Word.to_nat(n, Word.add(n, a, b))
  +P = Fuel.pow2(n)
  +ev0 = Fuel.adc_val(n, a, b, False{})
  +ev = {(%hco :
    {Nat.add(S, Fuel.if_pow(_, P)) == Nat.add(A, D) : Nat}; ev0) :
    {Nat.add(S, Fuel.if_pow(co, P)) == Nat.add(A, D) : Nat}}
  Fuel.cout_false_of_le.go(co, A, D, S, P, hle, Fuel.word_lt_pow2(n, b), ev)

def Fuel.word_add_to_nat(+n: Nat, +aw: Word(n), +bw: Word(n),
  fit: {Cmp.is_le(Word.cmp(n, aw, Word.add(n, aw, bw))) == True{} : Bool}) ->
  {Word.to_nat(n, Word.add(n, aw, bw)) == Nat.add(Word.to_nat(n, aw), Word.to_nat(n, bw)) : Nat}:
  +hle1 = {(%Equal.sym(Cmp, Nat.cmp(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw))),
    Word.cmp(n, aw, Word.add(n, aw, bw)), Fuel.cmp_nat(n, aw, Word.add(n, aw, bw))) :
    {Cmp.is_le(_) == True{} : Bool}; fit) :
    {Cmp.is_le(Nat.cmp(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw)))) == True{} : Bool}}
  +hle = {(%Equal.sym(Bool, Nat.is_le(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw))),
    Cmp.is_le(Nat.cmp(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw)))),
    Fuel.nat_is_le_eq_cmp(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw)))) :
    {_ == True{} : Bool}; hle1) :
    {Nat.is_le(Word.to_nat(n, aw), Word.to_nat(n, Word.add(n, aw, bw))) == True{} : Bool}}
  Fuel.cout_false_of_le(n, aw, bw, hle, Fuel.cout(n, aw, bw, False{}), {==})

def Fuel.u32_add_to_nat(+f1: U32, +f2: U32, fit: {U32.is_le(f1, U32.add(f1, f2)) == True{} : Bool}) ->
  {U32.to_nat(U32.add(f1, f2)) == Nat.add(U32.to_nat(f1), U32.to_nat(f2)) : Nat}:
  match f1 f2:
    case U32{+aw} U32{+bw}:
      Fuel.word_add_to_nat(32n, aw, bw, fit)

def Fuel.resumable.case(~S: Data, ~step: S -> Maybe<&2, S>, +f1: U32, +f2: U32, +s: S,
  r1: Inc.FuelResult<S>,
  hr1: {Fuel.iter(~S, ~step, U32.to_nat(f1), Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, f1}) == r1 : Inc.FuelResult<S>}) ->
  {Inc.Fuel.resume(~S, ~step, f2, r1) == Fuel.iter(~S, ~step, U32.to_nat(f2), Fuel.add_left(S, f2, r1)) : Inc.FuelResult<S>}:
  match r1:
    case Inc.FuelResult{+s1, Inc.FuelStatus.fixpoint{}, +l1}:
      Equal.sym(Inc.FuelResult<S>,
        Fuel.iter(~S, ~step, U32.to_nat(f2), Inc.FuelResult{s1, Inc.FuelStatus.fixpoint{}, U32.add(l1, f2)}),
        Inc.FuelResult{s1, Inc.FuelStatus.fixpoint{}, U32.add(l1, f2)},
        Fuel.iter_fix(~S, ~step, U32.to_nat(f2), s1, U32.add(l1, f2)))
    case Inc.FuelResult{+s1, Inc.FuelStatus.out_of_fuel{}, +l1}:
      +ez = Fuel.iter_out_zero(~S, ~step, U32.to_nat(f1), s, f1, {==}, s1, l1, hr1)
      %Equal.sym(U32, l1, U32{Word.zero(32n)}, ez) :
        {Inc.Fuel.advance(~S, ~step, f2, s1) == Fuel.iter(~S, ~step, U32.to_nat(f2), Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, U32.add(_, f2)}) : Inc.FuelResult<S>}
      %Equal.sym(U32, U32.add(U32{Word.zero(32n)}, f2), f2, Fuel.u32_add_zero(f2)) :
        {Inc.Fuel.advance(~S, ~step, f2, s1) == Fuel.iter(~S, ~step, U32.to_nat(f2), Inc.FuelResult{s1, Inc.FuelStatus.out_of_fuel{}, _}) : Inc.FuelResult<S>}
      Fuel.advance_eq_iter(~S, ~step, f2, s1)

def Fuel.advance_resumable(
  ~S: Data, ~step: S -> Maybe<&2, S>, +f1: U32, +f2: U32, +s: S,
  fit: {U32.is_le(f1, U32.add(f1, f2)) == True{} : Bool}
) -> {Inc.Fuel.resume(~S, ~step, f2, Inc.Fuel.advance(~S, ~step, f1, s)) ==
      Inc.Fuel.advance(~S, ~step, U32.add(f1, f2), s) : Inc.FuelResult<S>}:
  +r0 = {Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, f1} : Inc.FuelResult<S>}
  +r1 = {Fuel.iter(~S, ~step, U32.to_nat(f1), r0) : Inc.FuelResult<S>}
  %Equal.sym(Inc.FuelResult<S>, Inc.Fuel.advance(~S, ~step, f1, s), r1, Fuel.advance_eq_iter(~S, ~step, f1, s)) :
    {Inc.Fuel.resume(~S, ~step, f2, _) == Inc.Fuel.advance(~S, ~step, U32.add(f1, f2), s) : Inc.FuelResult<S>}
  %Equal.sym(Inc.FuelResult<S>, Inc.Fuel.advance(~S, ~step, U32.add(f1, f2), s),
    Fuel.iter(~S, ~step, U32.to_nat(U32.add(f1, f2)), Inc.FuelResult{s, Inc.FuelStatus.out_of_fuel{}, U32.add(f1, f2)}),
    Fuel.advance_eq_iter(~S, ~step, U32.add(f1, f2), s)) :
    {Inc.Fuel.resume(~S, ~step, f2, r1) == _ : Inc.FuelResult<S>}
  %Equal.sym(Nat, U32.to_nat(U32.add(f1, f2)), Nat.add(U32.to_nat(f1), U32.to_nat(f2)),
    Fuel.u32_add_to_nat(f1, f2, fit)) :
    {Inc.Fuel.resume(~S, ~step, f2, r1) == Fuel.iter(~S, ~step, _, Fuel.add_left(S, f2, r0)) : Inc.FuelResult<S>}
  %Fuel.iter_add(~S, ~step, U32.to_nat(f1), U32.to_nat(f2), Fuel.add_left(S, f2, r0)) :
    {Inc.Fuel.resume(~S, ~step, f2, r1) == _ : Inc.FuelResult<S>}
  %Equal.sym(Inc.FuelResult<S>, Fuel.iter(~S, ~step, U32.to_nat(f1), Fuel.add_left(S, f2, r0)),
    Fuel.add_left(S, f2, r1),
    Fuel.iter_shift(~S, ~step, U32.to_nat(f1), f2, r0)) :
    {Inc.Fuel.resume(~S, ~step, f2, r1) == Fuel.iter(~S, ~step, U32.to_nat(f2), _) : Inc.FuelResult<S>}
  Fuel.resumable.case(~S, ~step, f1, f2, s, r1, {==})
