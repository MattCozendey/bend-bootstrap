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

# the place of the code c and the index r is at most n - 1 steps down: Table.put reaches it
# with the fuel n
def fits(n: Nat, c: Nat, +r: Nat) -> Bool:
  match n c:
    case 0n _:
      False{}
    case 1n+_ 0n:
      True{}
    case 1n+m 1n+_:
      fits(m, M.Table.code(r), M.Table.rest(r))

# the number of the part that the code 1 + k says
def part(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      2n
    case _:
      3n

def both(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}:
      False{}
    case True{}:
      b

# the code c with the index r, and the code d with the index s, say one place
def same(c: Nat, d: Nat, r: Nat, s: Nat) -> Bool:
  match c d:
    case 0n 0n:
      True{}
    case 0n 1n+_:
      False{}
    case 1n+_ 0n:
      False{}
    case 1n+k 1n+l:
      both(Nat.is_eq(part(k), part(l)), Nat.is_eq(r, s))

# 4 * q + r
def join(q: Nat, r: Nat) -> Nat:
  match q:
    case 0n:
      r
    case 1n+p:
      4n+join(p, r)

# Quarters
# --------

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

# the quarter of 4 + k is one more than the quarter of k
def div_step(k: Nat) -> {Nat.div(4n+k, 4n) == 1n+Nat.div(k, 4n) : Nat}:
  divmod_go_div(k, 3n, 0n, 0n)

# 4 + k and k have one remainder by 4
def mod_step(k: Nat) -> {Nat.mod(4n+k, 4n) == Nat.mod(k, 4n) : Nat}:
  divmod_go_mod(k, 3n, 0n, 0n)

# a number is 4 times its quarter, plus the part of its remainder
def rebuild(j: Nat) -> {join(Nat.div(j, 4n), part(Nat.mod(j, 4n))) == j : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+j1:
      match j1:
        case 0n:
          {==}
        case 1n+j2:
          match j2:
            case 0n:
              {==}
            case 1n+j3:
              match j3:
                case 0n:
                  {==}
                case 1n+k:
                  +k = k
                  %Equal.sym(Nat, Nat.div(4n+k, 4n), 1n+Nat.div(k, 4n), div_step(k)) :
                    {join(_, part(Nat.mod(4n+k, 4n))) == 4n+k : Nat}
                  %Equal.sym(Nat, Nat.mod(4n+k, 4n), Nat.mod(k, 4n), mod_step(k)) :
                    {4n+join(Nat.div(k, 4n), part(_)) == 4n+k : Nat}
                  %Equal.sym(Nat, join(Nat.div(k, 4n), part(Nat.mod(k, 4n))), k, rebuild(k)) :
                    {4n+_ == 4n+k : Nat}
                  {==}

def eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      eq_refl(ap)

def eq_true(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      no({0n == 1n+bp : Nat}, Equal.sym(Bool, False{}, True{}, e))
    case 1n+ap 0n:
      no({1n+ap == 0n : Nat}, Equal.sym(Bool, False{}, True{}, e))
    case 1n+ap 1n+bp:
      +ap = ap
      %eq_true(ap, bp, e) : {1n+ap == 1n+_ : Nat}
      {==}

def quarters_differ.go(
  +a: Nat,
  +b: Nat,
  x: Bool,
  y: Bool,
  hx: {x == Nat.is_eq(part(Nat.mod(a, 4n)), part(Nat.mod(b, 4n))) : Bool},
  hy: {y == Nat.is_eq(Nat.div(a, 4n), Nat.div(b, 4n)) : Bool},
  ne: {Nat.is_eq(a, b) == False{} : Bool}
) -> {both(x, y) == False{} : Bool}:
  match x y:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      no(
        {True{} == False{} : Bool},
        Equal.trans(
          Bool,
          True{},
          Nat.is_eq(a, b),
          False{},
          Equal.sym(
            Bool,
            Nat.is_eq(a, b),
            True{},
            (%Equal.trans(
              Nat,
              a,
              join(Nat.div(a, 4n), part(Nat.mod(a, 4n))),
              b,
              Equal.sym(Nat, join(Nat.div(a, 4n), part(Nat.mod(a, 4n))), a, rebuild(a)),
              Equal.trans(
                Nat,
                join(Nat.div(a, 4n), part(Nat.mod(a, 4n))),
                join(Nat.div(b, 4n), part(Nat.mod(b, 4n))),
                b,
                (%eq_true(Nat.div(a, 4n), Nat.div(b, 4n), Equal.sym(Bool, True{}, Nat.is_eq(Nat.div(a, 4n), Nat.div(b, 4n)), hy)) : {join(Nat.div(a, 4n), part(Nat.mod(a, 4n))) == join(_, part(Nat.mod(b, 4n))) : Nat}; (%eq_true(part(Nat.mod(a, 4n)), part(Nat.mod(b, 4n)), Equal.sym(Bool, True{}, Nat.is_eq(part(Nat.mod(a, 4n)), part(Nat.mod(b, 4n))), hx)) : {join(Nat.div(a, 4n), part(Nat.mod(a, 4n))) == join(Nat.div(a, 4n), _) : Nat}; {==})),
                rebuild(b)
              )
            ) : {Nat.is_eq(a, _) == True{} : Bool}; eq_refl(a))
          ),
          ne
        )
      )

# two numbers that differ have quarters that differ, or remainders by 4 that differ
def quarters_differ(
  +a: Nat,
  +b: Nat,
  ne: {Nat.is_eq(a, b) == False{} : Bool}
) -> {both(Nat.is_eq(part(Nat.mod(a, 4n)), part(Nat.mod(b, 4n))), Nat.is_eq(Nat.div(a, 4n), Nat.div(b, 4n))) == False{} : Bool}:
  quarters_differ.go(
    a,
    b,
    Nat.is_eq(part(Nat.mod(a, 4n)), part(Nat.mod(b, 4n))),
    Nat.is_eq(Nat.div(a, 4n), Nat.div(b, 4n)),
    {==},
    {==},
    ne
  )

# two indexes that differ say two places
def place_differ(
  i: Nat,
  j: Nat,
  ne: {Nat.is_eq(i, j) == False{} : Bool}
) -> {same(M.Table.code(i), M.Table.code(j), M.Table.rest(i), M.Table.rest(j)) == False{} : Bool}:
  match i j:
    case 0n 0n:
      ne
    case 0n 1n+jj:
      {==}
    case 1n+ii 0n:
      {==}
    case 1n+ii 1n+jj:
      quarters_differ(ii, jj, ne)

# The quarter of j is at most j
# -----------------------------

def le_zero(m: Nat) -> {Nat.is_le(0n, m) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      {==}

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

# what is under m has its quarter under m
def quarter_le(j: Nat, m: Nat, le: {Nat.is_le(j, m) == True{} : Bool}) -> {Nat.is_le(Nat.div(j, 4n), m) == True{} : Bool}:
  match j:
    case 0n:
      le
    case 1n+j1:
      match j1:
        case 0n:
          le_zero(m)
        case 1n+j2:
          match j2:
            case 0n:
              le_zero(m)
            case 1n+j3:
              match j3:
                case 0n:
                  le_zero(m)
                case 1n+k:
                  match m:
                    case 0n:
                      no({Nat.is_le(Nat.div(4n+k, 4n), 0n) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, le))
                    case 1n+mp:
                      +k = k
                      +mp = mp
                      %Equal.sym(Nat, Nat.div(4n+k, 4n), 1n+Nat.div(k, 4n), div_step(k)) :
                        {Cmp.is_le(Nat.cmp(_, 1n+mp)) == True{} : Bool}
                      quarter_le(k, mp, le_succ(4n+k, 3n+mp, le_succ(4n+k, 2n+mp, le_succ(4n+k, 1n+mp, le))))

# the fuel 1 + m reaches each index that is at most m
def fits_le(m: Nat, i: Nat, le: {Nat.is_le(i, m) == True{} : Bool}) -> {fits(1n+m, M.Table.code(i), M.Table.rest(i)) == True{} : Bool}:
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
          fits_le(mp, Nat.div(ip, 4n), quarter_le(ip, mp, le))

def le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      le_refl(ap)

# A put
# -----

# a put that reaches its place sets the value at it
def put_same(
  -V: Data,
  +n: Nat,
  +t: M.Table<V>,
  +c: Nat,
  +r: Nat,
  +v: Maybe<&2, V>,
  +ok: {fits(n, c, r) == True{} : Bool}
) -> {M.Table.at(V, M.Table.put(V, n, t, c, r, v), c, r) == v : Maybe<&2, V>}:
  match n t c:
    case 0n u k:
      no({M.Table.at(V, M.Table.put(V, 0n, u, k, r, v), k, r) == v : Maybe<&2, V>}, Equal.sym(Bool, False{}, True{}, ok))
    case 1n+m M.Table.none{} 0n:
      {==}
    case 1n+m M.Table.none{} 1n:
      put_same(V, m, M.Table.none{}, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.none{} 2n:
      put_same(V, m, M.Table.none{}, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.none{} 3n:
      put_same(V, m, M.Table.none{}, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.none{} 4n+_:
      put_same(V, m, M.Table.none{}, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.node{w, a, b, x, y} 0n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 1n:
      put_same(V, m, a, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.node{w, a, b, x, y} 2n:
      put_same(V, m, b, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.node{w, a, b, x, y} 3n:
      put_same(V, m, x, M.Table.code(r), M.Table.rest(r), v, ok)
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_:
      put_same(V, m, y, M.Table.code(r), M.Table.rest(r), v, ok)

# a put keeps the value at each other place, with any fuel
def put_other(
  -V: Data,
  +n: Nat,
  +t: M.Table<V>,
  +c: Nat,
  +d: Nat,
  +r: Nat,
  +s: Nat,
  +v: Maybe<&2, V>,
  +ne: {same(c, d, r, s) == False{} : Bool}
) -> {M.Table.at(V, M.Table.put(V, n, t, c, r, v), d, s) == M.Table.at(V, t, d, s) : Maybe<&2, V>}:
  match n t c d:
    case 0n u k l:
      {==}
    case 1n+m M.Table.none{} 0n 0n:
      no({M.Table.at(V, M.Table.put(V, 1n+m, M.Table.none{}, 0n, r, v), 0n, s) == M.Table.at(V, M.Table.none{}, 0n, s) : Maybe<&2, V>}, ne)
    case 1n+m M.Table.none{} 0n 1n:
      {==}
    case 1n+m M.Table.none{} 0n 2n:
      {==}
    case 1n+m M.Table.none{} 0n 3n:
      {==}
    case 1n+m M.Table.none{} 0n 4n+_:
      {==}
    case 1n+m M.Table.none{} 1n 0n:
      {==}
    case 1n+m M.Table.none{} 1n 1n:
      put_other(V, m, M.Table.none{}, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.none{} 1n 2n:
      {==}
    case 1n+m M.Table.none{} 1n 3n:
      {==}
    case 1n+m M.Table.none{} 1n 4n+_:
      {==}
    case 1n+m M.Table.none{} 2n 0n:
      {==}
    case 1n+m M.Table.none{} 2n 1n:
      {==}
    case 1n+m M.Table.none{} 2n 2n:
      put_other(V, m, M.Table.none{}, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.none{} 2n 3n:
      {==}
    case 1n+m M.Table.none{} 2n 4n+_:
      {==}
    case 1n+m M.Table.none{} 3n 0n:
      {==}
    case 1n+m M.Table.none{} 3n 1n:
      {==}
    case 1n+m M.Table.none{} 3n 2n:
      {==}
    case 1n+m M.Table.none{} 3n 3n:
      put_other(V, m, M.Table.none{}, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.none{} 3n 4n+_:
      {==}
    case 1n+m M.Table.none{} 4n+_ 0n:
      {==}
    case 1n+m M.Table.none{} 4n+_ 1n:
      {==}
    case 1n+m M.Table.none{} 4n+_ 2n:
      {==}
    case 1n+m M.Table.none{} 4n+_ 3n:
      {==}
    case 1n+m M.Table.none{} 4n+_ 4n+_:
      put_other(V, m, M.Table.none{}, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.node{w, a, b, x, y} 0n 0n:
      no({M.Table.at(V, M.Table.put(V, 1n+m, M.Table.node{w, a, b, x, y}, 0n, r, v), 0n, s) == M.Table.at(V, M.Table.node{w, a, b, x, y}, 0n, s) : Maybe<&2, V>}, ne)
    case 1n+m M.Table.node{w, a, b, x, y} 0n 1n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 0n 2n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 0n 3n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 0n 4n+_:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 1n 0n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 1n 1n:
      put_other(V, m, a, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.node{w, a, b, x, y} 1n 2n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 1n 3n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 1n 4n+_:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 2n 0n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 2n 1n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 2n 2n:
      put_other(V, m, b, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.node{w, a, b, x, y} 2n 3n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 2n 4n+_:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 3n 0n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 3n 1n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 3n 2n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 3n 3n:
      put_other(V, m, x, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))
    case 1n+m M.Table.node{w, a, b, x, y} 3n 4n+_:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_ 0n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_ 1n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_ 2n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_ 3n:
      {==}
    case 1n+m M.Table.node{w, a, b, x, y} 4n+_ 4n+_:
      put_other(V, m, y, M.Table.code(r), M.Table.code(s), M.Table.rest(r), M.Table.rest(s), v, place_differ(r, s, ne))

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
  put_same(V, 1n+i, t, M.Table.code(i), M.Table.rest(i), v, fits_le(i, i, le_refl(i)))

# a get at each other index gives what it gave before the set
def get_set_other(
  -V: Data,
  +i: Nat,
  j: Nat,
  t: M.Table<V>,
  v: Maybe<&2, V>,
  ne: {Nat.is_eq(i, j) == False{} : Bool}
) -> {M.Table.get(V, M.Table.set(V, i, t, v), j) == M.Table.get(V, t, j) : Maybe<&2, V>}:
  +j = j
  put_other(V, 1n+i, t, M.Table.code(i), M.Table.code(j), M.Table.rest(i), M.Table.rest(j), v, place_differ(i, j, ne))
