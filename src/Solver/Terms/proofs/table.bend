import Base
import ../machine.bend as M

# The table by index: its laws
# ============================

# Helpers
# -------

def is_true(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# True is not False
def no(-T: Type, e: {True{} == False{} : Bool}) -> T:
  Empty.absurd(T, (%e : is_true(_); Unit{} : Empty))

# the index i is at most n - 1 steps down: Table.put reaches it with the fuel n
def fits(n: Nat, i: Nat) -> Bool:
  match n i:
    case 0n _:
      False{}
    case 1n+_ 0n:
      True{}
    case 1n+m 1n+j:
      fits(m, Nat.div(j, 2n))

# Halves
# ------

def divmod_go_div(n: Nat, m: Nat, d: Nat, r: Nat) -> {Nat.div.go(Nat.divmod.go(n, m, 1n+d, r)) == 1n+Nat.div.go(Nat.divmod.go(n, m, d, r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match m:
        case 0n:
          divmod_go_div(np, r, 1n+d, 0n)
        case 1n+mp:
          divmod_go_div(np, mp, d, 1n+r)

def divmod_go_mod(n: Nat, m: Nat, d: Nat, r: Nat) -> {Nat.mod.go(Nat.divmod.go(n, m, 1n+d, r)) == Nat.mod.go(Nat.divmod.go(n, m, d, r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match m:
        case 0n:
          divmod_go_mod(np, r, 1n+d, 0n)
        case 1n+mp:
          divmod_go_mod(np, mp, d, 1n+r)

# the half of 2 + k is one more than the half of k
def div_step(k: Nat) -> {Nat.div(2n+k, 2n) == 1n+Nat.div(k, 2n) : Nat}:
  divmod_go_div(k, 1n, 0n, 0n)

# 2 + k is even when k is
def mod_step(k: Nat) -> {Nat.mod(2n+k, 2n) == Nat.mod(k, 2n) : Nat}:
  divmod_go_mod(k, 1n, 0n, 0n)

# two numbers that differ, and are both even or both odd, have halves that differ
def halves_differ(
  a: Nat,
  b: Nat,
  ne: {Nat.is_eq(a, b) == False{} : Bool},
  par: {Nat.is_eq(Nat.mod(a, 2n), 0n) == Nat.is_eq(Nat.mod(b, 2n), 0n) : Bool}
) -> {Nat.is_eq(Nat.div(a, 2n), Nat.div(b, 2n)) == False{} : Bool}:
  match a:
    case 0n:
      match b:
        case 0n:
          ne
        case 1n+bp:
          match bp:
            case 0n:
              par
            case 1n+bpp:
              %Equal.sym(Nat, Nat.div(2n+bpp, 2n), 1n+Nat.div(bpp, 2n), div_step(bpp)) : {Cmp.is_eq(Nat.cmp(0n, _)) == False{} : Bool}; {==}
    case 1n+ap:
      match ap:
        case 0n:
          match b:
            case 0n:
              Equal.sym(Bool, False{}, True{}, par)
            case 1n+bp:
              match bp:
                case 0n:
                  ne
                case 1n+bpp:
                  %Equal.sym(Nat, Nat.div(2n+bpp, 2n), 1n+Nat.div(bpp, 2n), div_step(bpp)) : {Cmp.is_eq(Nat.cmp(0n, _)) == False{} : Bool}; {==}
        case 1n+app:
          match b:
            case 0n:
              %Equal.sym(Nat, Nat.div(2n+app, 2n), 1n+Nat.div(app, 2n), div_step(app)) : {Cmp.is_eq(Nat.cmp(_, 0n)) == False{} : Bool}; {==}
            case 1n+bp:
              match bp:
                case 0n:
                  %Equal.sym(Nat, Nat.div(2n+app, 2n), 1n+Nat.div(app, 2n), div_step(app)) : {Cmp.is_eq(Nat.cmp(_, 0n)) == False{} : Bool}; {==}
                case 1n+bpp:
                  +app = app
                  +bpp = bpp
                  %Equal.sym(Nat, Nat.div(2n+app, 2n), 1n+Nat.div(app, 2n), div_step(app)) : {Cmp.is_eq(Nat.cmp(_, Nat.div.go(Nat.divmod.go(bpp, 1n, 1n, 0n)))) == False{} : Bool}; %Equal.sym(Nat, Nat.div(2n+bpp, 2n), 1n+Nat.div(bpp, 2n), div_step(bpp)) : {Cmp.is_eq(Nat.cmp(1n+Nat.div(app, 2n), _)) == False{} : Bool}; halves_differ(app, bpp, ne, (%mod_step(app) : {Cmp.is_eq(Nat.cmp(_, 0n)) == Nat.is_eq(Nat.mod(bpp, 2n), 0n) : Bool}; (%mod_step(bpp) : {Cmp.is_eq(Nat.cmp(Nat.mod(2n+app, 2n), 0n)) == Cmp.is_eq(Nat.cmp(_, 0n)) : Bool}; par)))

# The half of j is at most j
# --------------------------

def le_succ(a: Nat, b: Nat, le: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd({Nat.is_le(1n+ap, 1n) == True{} : Bool}, {(%le : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+bp:
          le_succ(ap, bp, le)

# what is under m has its half under m
def half_le(j: Nat, m: Nat, le: {Nat.is_le(j, m) == True{} : Bool}) -> {Nat.is_le(Nat.div(j, 2n), m) == True{} : Bool}:
  match j:
    case 0n:
      le
    case 1n+jp:
      match jp:
        case 0n:
          le_succ(1n, m, le)
        case 1n+jpp:
          match m:
            case 0n:
              Empty.absurd({Nat.is_le(Nat.div(2n+jpp, 2n), 0n) == True{} : Bool}, {(%le : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case 1n+mp:
              +jpp = jpp
              +mp = mp
              %Equal.sym(Nat, Nat.div(2n+jpp, 2n), 1n+Nat.div(jpp, 2n), div_step(jpp)) :
                {Cmp.is_le(Nat.cmp(_, 1n+mp)) == True{} : Bool}
              half_le(jpp, mp, le_succ(2n+jpp, 1n+mp, le))

# an index fits in one step more than its own number
def fits_le(m: Nat, i: Nat, le: {Nat.is_le(i, m) == True{} : Bool}) -> {fits(1n+m, i) == True{} : Bool}:
  match m:
    case 0n:
      match i:
        case 0n:
          {==}
        case 1n+ip:
          le
    case 1n+mp:
      match i:
        case 0n:
          {==}
        case 1n+ip:
          +mp = mp
          +ip = ip
          fits_le(mp, Nat.div.go(Nat.divmod.go(ip, 1n, 0n, 0n)), half_le(ip, mp, le))

def le_refl.g1(
  +a: Nat,
  +x: Cmp,
  +hx: {x == Nat.cmp(a, a) : Cmp}) ->
  {Cmp.is_le(x) == True{} : Bool}:
  match a:
    case 0n:
      %Equal.sym(Cmp, x, EQ{}, hx) :
        {Cmp.is_le(_) == True{} : Bool}
      {==}
    case 1n+ap:
      le_refl.g1(ap, x, hx)

def le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  +a = a
  le_refl.g1(a, Nat.cmp(a, a), {==})

# An index under 2^n - 1 fits in n steps
# -------------------------------------

def add_succ(a: Nat, b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      %Equal.sym(Nat, Nat.add(ap, 1n+b), 1n+Nat.add(ap, b), add_succ(ap, b)) :
        {1n+_ == 1n+Nat.add(1n+ap, b) : Nat}
      {==}

# what is under 2 * p has its half under p
def half_lt(j: Nat, p: Nat, lt: {Nat.is_lt(j, Nat.add(p, Nat.add(p, 0n))) == True{} : Bool}) -> {Nat.is_lt(Nat.div(j, 2n), p) == True{} : Bool}:
  match j:
    case 0n:
      match p:
        case 0n:
          lt
        case 1n+pp:
          {==}
    case 1n+jp:
      match jp:
        case 0n:
          match p:
            case 0n:
              lt
            case 1n+pp:
              {==}
        case 1n+jpp:
          match p:
            case 0n:
              Empty.absurd({Nat.is_lt(Nat.div(2n+jpp, 2n), 0n) == True{} : Bool}, {(%lt : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case 1n+pp:
              match pp:
                case 0n:
                  +jpp = jpp
                  %Equal.sym(Nat, Nat.div(2n+jpp, 2n), 1n+Nat.div(jpp, 2n), div_step(jpp)) :
                    {Cmp.is_lt(Nat.cmp(_, 1n)) == True{} : Bool}
                  half_lt(jpp, 0n, lt)
                case 1n+ppp:
                  +jpp = jpp
                  +ppp = ppp
                  %Equal.sym(Nat, Nat.div(2n+jpp, 2n), 1n+Nat.div(jpp, 2n), div_step(jpp)) :
                    {Cmp.is_lt(Nat.cmp(_, 2n+ppp)) == True{} : Bool}
                  half_lt(jpp, 1n+ppp, (%lt : {Nat.is_lt(jpp, Nat.add(1n+ppp, Nat.add(1n+ppp, 0n))) == _ : Bool}; (%Equal.sym(Nat, Nat.add(ppp, 2n+Nat.add(ppp, 0n)), 1n+Nat.add(ppp, 1n+Nat.add(ppp, 0n)), add_succ(ppp, 1n+Nat.add(ppp, 0n))) : {Nat.is_lt(jpp, Nat.add(1n+ppp, Nat.add(1n+ppp, 0n))) == Cmp.is_lt(Nat.cmp(jpp, _)) : Bool}; {==})))

# an index i with 1 + i under 2^n fits in n steps
def fits_under(
  n: Nat,
  i: Nat,
  lt: {Nat.is_lt(1n+i, Nat.pow(2n, n)) == True{} : Bool}
) -> {fits(n, i) == True{} : Bool}:
  match n i:
    case 0n 0n:
      no({fits(0n, 0n) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, lt))
    case 0n 1n+j:
      no({fits(0n, 1n+j) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, lt))
    case 1n+m 0n:
      {==}
    case 1n+m 1n+j:
      +m = m
      +j = j
      fits_under(
        m,
        Nat.div(j, 2n),
        (%div_step(j) : {Nat.is_lt(_, Nat.pow(2n, m)) == True{} : Bool}; half_lt(2n+j, Nat.pow(2n, m), lt))
      )

# A get, by the parts of the table
# --------------------------------

def get_zero(-V: Data, t: M.Table<V>) -> {M.Table.get(V, t, 0n) == M.Table.here(V, t) : Maybe<&2, V>}:
  match t:
    case M.Table.none{}:
      {==}
    case M.Table.node{v, lo, hi}:
      {==}

def get_succ.g9(
  -V: Data,
  +j: Nat,
  +x: Bool,
  +hx: {x == Cmp.is_eq(Nat.cmp(Nat.mod.go(Nat.divmod.go(j, 1n, 0n, 0n)), 0n)) : Bool}) ->
  {None{} == M.Table.pick(Maybe<&2, V>, x, u => M.Table.get(V, M.Table.lo(V, M.Table.none{}), Nat.div(j, 2n)), u => M.Table.get(V, M.Table.hi(V, M.Table.none{}), Nat.div(j, 2n))) : Maybe<&2, V>}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def get_succ(
  -V: Data,
  t: M.Table<V>,
  j: Nat
) -> {
  M.Table.get(V, t, 1n+j) ==
  M.Table.pick(
    Maybe<&2, V>,
    Nat.is_eq(Nat.mod(j, 2n), 0n),
    u => M.Table.get(V, M.Table.lo(V, t), Nat.div(j, 2n)),
    u => M.Table.get(V, M.Table.hi(V, t), Nat.div(j, 2n))
  ) : Maybe<&2, V>
}:
  match t:
    case M.Table.none{}:
      +j = j
      get_succ.g9(V, j, Cmp.is_eq(Nat.cmp(Nat.mod.go(Nat.divmod.go(j, 1n, 0n, 0n)), 0n)), {==})
    case M.Table.node{v, lo, hi}:
      {==}

# One step of a put
# -----------------

# the value at the root stays
def here_pick(
  -V: Data,
  b: Bool,
  h: Maybe<&2, V>,
  lo: M.Table<V>,
  hi: M.Table<V>,
  plo: M.Table<V>,
  phi: M.Table<V>
) -> {
  M.Table.here(V, M.Table.pick(M.Table<V>, b, u => M.Table.node{h, plo, hi}, u => M.Table.node{h, lo, phi})) == h : Maybe<&2, V>
}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a get under a node that a put changed on the side ba, when the put keeps the get on its side
def kept_pick(
  -V: Data,
  ba: Bool,
  bb: Bool,
  h: Maybe<&2, V>,
  lo: M.Table<V>,
  hi: M.Table<V>,
  plo: M.Table<V>,
  phi: M.Table<V>,
  x: Nat,
  l: {ba == bb : Bool} -> {M.Table.get(V, plo, x) == M.Table.get(V, lo, x) : Maybe<&2, V>},
  r: {ba == bb : Bool} -> {M.Table.get(V, phi, x) == M.Table.get(V, hi, x) : Maybe<&2, V>}
) -> {
  M.Table.pick(
    Maybe<&2, V>,
    bb,
    u => M.Table.get(V, M.Table.lo(V, M.Table.pick(M.Table<V>, ba, u => M.Table.node{h, plo, hi}, u => M.Table.node{h, lo, phi})), x),
    u => M.Table.get(V, M.Table.hi(V, M.Table.pick(M.Table<V>, ba, u => M.Table.node{h, plo, hi}, u => M.Table.node{h, lo, phi})), x)
  ) ==
  M.Table.pick(Maybe<&2, V>, bb, u => M.Table.get(V, lo, x), u => M.Table.get(V, hi, x)) : Maybe<&2, V>
}:
  match ba bb:
    case True{} True{}:
      l({==})
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      r({==})

# a get under a node that a put changed, on the side of the put
def same_pick(
  -V: Data,
  b: Bool,
  h: Maybe<&2, V>,
  lo: M.Table<V>,
  hi: M.Table<V>,
  plo: M.Table<V>,
  phi: M.Table<V>,
  x: Nat,
  v: Maybe<&2, V>,
  l: {M.Table.get(V, plo, x) == v : Maybe<&2, V>},
  r: {M.Table.get(V, phi, x) == v : Maybe<&2, V>}
) -> {
  M.Table.pick(
    Maybe<&2, V>,
    b,
    u => M.Table.get(V, M.Table.lo(V, M.Table.pick(M.Table<V>, b, u => M.Table.node{h, plo, hi}, u => M.Table.node{h, lo, phi})), x),
    u => M.Table.get(V, M.Table.hi(V, M.Table.pick(M.Table<V>, b, u => M.Table.node{h, plo, hi}, u => M.Table.node{h, lo, phi})), x)
  ) == v : Maybe<&2, V>
}:
  match b:
    case False{}:
      r
    case True{}:
      l

# A put
# -----

# a put keeps the get at each other index, with any fuel
def put_other(
  -V: Data,
  +n: Nat,
  +i: Nat,
  +t: M.Table<V>,
  +v: Maybe<&2, V>,
  +j: Nat,
  +ne: {Nat.is_eq(i, j) == False{} : Bool}
) -> {M.Table.get(V, M.Table.put(V, n, i, t, v), j) == M.Table.get(V, t, j) : Maybe<&2, V>}:
  match n i j:
    case 0n _ _:
      {==}
    case 1n+m 0n 0n:
      no({M.Table.get(V, M.Table.put(V, 1n+m, 0n, t, v), 0n) == M.Table.get(V, t, 0n) : Maybe<&2, V>}, ne)
    case 1n+m 0n 1n+jj:
      Equal.sym(
        Maybe<&2, V>,
        M.Table.get(V, t, 1n+jj),
        M.Table.get(V, M.Table.put(V, 1n+m, 0n, t, v), 1n+jj),
        get_succ(V, t, jj)
      )
    case 1n+m 1n+ii 0n:
      Equal.trans(
        Maybe<&2, V>,
        M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 0n),
        M.Table.here(V, t),
        M.Table.get(V, t, 0n),
        Equal.trans(
          Maybe<&2, V>,
          M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 0n),
          M.Table.here(V, M.Table.put(V, 1n+m, 1n+ii, t, v)),
          M.Table.here(V, t),
          get_zero(V, M.Table.put(V, 1n+m, 1n+ii, t, v)),
          here_pick(
            V,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            M.Table.here(V, t),
            M.Table.lo(V, t),
            M.Table.hi(V, t),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v)
          )
        ),
        Equal.sym(Maybe<&2, V>, M.Table.get(V, t, 0n), M.Table.here(V, t), get_zero(V, t))
      )
    case 1n+m 1n+ii 1n+jj:
      +m = m
      +ii = ii
      +jj = jj
      Equal.trans(
        Maybe<&2, V>,
        M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 1n+jj),
        M.Table.pick(
          Maybe<&2, V>,
          Nat.is_eq(Nat.mod(jj, 2n), 0n),
          u => M.Table.get(V, M.Table.lo(V, t), Nat.div(jj, 2n)),
          u => M.Table.get(V, M.Table.hi(V, t), Nat.div(jj, 2n))
        ),
        M.Table.get(V, t, 1n+jj),
        Equal.trans(
          Maybe<&2, V>,
          M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 1n+jj),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(jj, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(jj, 2n)),
            u => M.Table.get(V, M.Table.hi(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(jj, 2n))
          ),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(jj, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, t), Nat.div(jj, 2n)),
            u => M.Table.get(V, M.Table.hi(V, t), Nat.div(jj, 2n))
          ),
          get_succ(V, M.Table.put(V, 1n+m, 1n+ii, t, v), jj),
          kept_pick(
            V,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            Nat.is_eq(Nat.mod(jj, 2n), 0n),
            M.Table.here(V, t),
            M.Table.lo(V, t),
            M.Table.hi(V, t),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v),
            Nat.div(jj, 2n),
            e => put_other(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v, Nat.div(jj, 2n), halves_differ(ii, jj, ne, e)),
            e => put_other(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v, Nat.div(jj, 2n), halves_differ(ii, jj, ne, e))
          )
        ),
        Equal.sym(
          Maybe<&2, V>,
          M.Table.get(V, t, 1n+jj),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(jj, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, t), Nat.div(jj, 2n)),
            u => M.Table.get(V, M.Table.hi(V, t), Nat.div(jj, 2n))
          ),
          get_succ(V, t, jj)
        )
      )

# a put that reaches its index sets the get at it
def put_same(
  -V: Data,
  +n: Nat,
  +i: Nat,
  +t: M.Table<V>,
  +v: Maybe<&2, V>,
  +ok: {fits(n, i) == True{} : Bool}
) -> {M.Table.get(V, M.Table.put(V, n, i, t, v), i) == v : Maybe<&2, V>}:
  match n i:
    case 0n _:
      no(
        {M.Table.get(V, M.Table.put(V, 0n, i, t, v), i) == v : Maybe<&2, V>},
        Equal.sym(Bool, False{}, True{}, ok)
      )
    case 1n+m 0n:
      {==}
    case 1n+m 1n+ii:
      +m = m
      +ii = ii
      Equal.trans(
        Maybe<&2, V>,
        M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 1n+ii),
        M.Table.pick(
          Maybe<&2, V>,
          Nat.is_eq(Nat.mod(ii, 2n), 0n),
          u => M.Table.get(V, M.Table.lo(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(ii, 2n)),
          u => M.Table.get(V, M.Table.hi(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(ii, 2n))
        ),
        v,
        get_succ(V, M.Table.put(V, 1n+m, 1n+ii, t, v), ii),
        same_pick(
          V,
          Nat.is_eq(Nat.mod(ii, 2n), 0n),
          M.Table.here(V, t),
          M.Table.lo(V, t),
          M.Table.hi(V, t),
          M.Table.put(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v),
          M.Table.put(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v),
          Nat.div(ii, 2n),
          v,
          put_same(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v, ok),
          put_same(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v, ok)
        )
      )

# a put that does not reach its index keeps the get at it
def put_short(
  -V: Data,
  +n: Nat,
  +i: Nat,
  +t: M.Table<V>,
  +v: Maybe<&2, V>,
  +short: {fits(n, i) == False{} : Bool}
) -> {M.Table.get(V, M.Table.put(V, n, i, t, v), i) == M.Table.get(V, t, i) : Maybe<&2, V>}:
  match n i:
    case 0n _:
      {==}
    case 1n+m 0n:
      no({M.Table.get(V, M.Table.put(V, 1n+m, 0n, t, v), 0n) == M.Table.get(V, t, 0n) : Maybe<&2, V>}, short)
    case 1n+m 1n+ii:
      +m = m
      +ii = ii
      Equal.trans(
        Maybe<&2, V>,
        M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 1n+ii),
        M.Table.pick(
          Maybe<&2, V>,
          Nat.is_eq(Nat.mod(ii, 2n), 0n),
          u => M.Table.get(V, M.Table.lo(V, t), Nat.div(ii, 2n)),
          u => M.Table.get(V, M.Table.hi(V, t), Nat.div(ii, 2n))
        ),
        M.Table.get(V, t, 1n+ii),
        Equal.trans(
          Maybe<&2, V>,
          M.Table.get(V, M.Table.put(V, 1n+m, 1n+ii, t, v), 1n+ii),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(ii, 2n)),
            u => M.Table.get(V, M.Table.hi(V, M.Table.put(V, 1n+m, 1n+ii, t, v)), Nat.div(ii, 2n))
          ),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, t), Nat.div(ii, 2n)),
            u => M.Table.get(V, M.Table.hi(V, t), Nat.div(ii, 2n))
          ),
          get_succ(V, M.Table.put(V, 1n+m, 1n+ii, t, v), ii),
          kept_pick(
            V,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            M.Table.here(V, t),
            M.Table.lo(V, t),
            M.Table.hi(V, t),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v),
            M.Table.put(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v),
            Nat.div(ii, 2n),
            e => put_short(V, m, Nat.div(ii, 2n), M.Table.lo(V, t), v, short),
            e => put_short(V, m, Nat.div(ii, 2n), M.Table.hi(V, t), v, short)
          )
        ),
        Equal.sym(
          Maybe<&2, V>,
          M.Table.get(V, t, 1n+ii),
          M.Table.pick(
            Maybe<&2, V>,
            Nat.is_eq(Nat.mod(ii, 2n), 0n),
            u => M.Table.get(V, M.Table.lo(V, t), Nat.div(ii, 2n)),
            u => M.Table.get(V, M.Table.hi(V, t), Nat.div(ii, 2n))
          ),
          get_succ(V, t, ii)
        )
      )

# The laws
# --------

# a get on the empty table gives nothing
def get_none(-V: Data, i: Nat) -> {M.Table.get(V, M.Table.none{}, i) == None{} : Maybe<&2, V>}:
  {==}

# a get at the index of a set gives what the set put
def get_set_same(
  -V: Data,
  +i: Nat,
  t: M.Table<V>,
  v: Maybe<&2, V>
) -> {M.Table.get(V, M.Table.set(V, i, t, v), i) == v : Maybe<&2, V>}:
  put_same(V, 1n+i, i, t, v, fits_le(i, i, le_refl(i)))

# a get at each other index gives what it gave before the set
def get_set_other(
  -V: Data,
  +i: Nat,
  j: Nat,
  t: M.Table<V>,
  v: Maybe<&2, V>,
  ne: {Nat.is_eq(i, j) == False{} : Bool}
) -> {M.Table.get(V, M.Table.set(V, i, t, v), j) == M.Table.get(V, t, j) : Maybe<&2, V>}:
  put_other(V, 1n+i, i, t, v, j, ne)
