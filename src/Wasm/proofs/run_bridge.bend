import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ./down.bend as Dn
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_names.bend as Nm
import ./run_host.bend as H
import ./run_inst.bend as In

# Run: the bridge from Down
# =========================
#
# A module that Down (down.bend) takes is in the subset of the run, and the
# old module that Down gives is its old module (B.T of simulation.bend).

# Maybe
# -----

def has(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

# None is not Some
def ns(-A: Data, -G: Type, +x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%Equal.sym(Maybe<&2, A>, None{}, Some{x}, h) : has(A, _)
    Unit{}))

def some.inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, h)

def bind.inv(
  -A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>, +y: B, h: {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>},
  -G: Type, k: @+x: A -> @hx: {m == Some{x} : Maybe<&2, A>} -> @hy: {f(x) == Some{y} : Maybe<&2, B>} -> G
) -> G:
  match m:
    case None{}:
      ns(B, G, y, h)
    case Some{+x}:
      k(x, {==}, h)

def map.inv(
  -A: Data, -B: Data, f: A -> B, m: Maybe<&2, A>, +y: B, h: {Maybe.map(&2, A, B, f, m) == Some{y} : Maybe<&2, B>},
  -G: Type, k: @+x: A -> @hx: {m == Some{x} : Maybe<&2, A>} -> @hy: {f(x) == y : B} -> G
) -> G:
  match m:
    case None{}:
      ns(B, G, y, h)
    case Some{+x}:
      k(x, {==}, some.inj(B, f(x), y, h))

def cons.inv(
  -A: Data, a: Maybe<&2, A>, b: Maybe<&2, List<&2, A>>, +ys: List<&2, A>, h: {Dn.cons(A, a, b) == Some{ys} : Maybe<&2, List<&2, A>>},
  -G: Type,
  k: @+y: A -> @+ys2: List<&2, A> -> @ha: {a == Some{y} : Maybe<&2, A>} -> @hb: {b == Some{ys2} : Maybe<&2, List<&2, A>>} ->
    @he: {Con{y, ys2} == ys : List<&2, A>} -> G
) -> G:
  match a:
    case None{}:
      ns(List<&2, A>, G, ys, h)
    case Some{+y}:
      match b:
        case None{}:
          ns(List<&2, A>, G, ys, h)
        case Some{+ys2}:
          k(y, ys2, {==}, {==}, some.inj(List<&2, A>, Con{y, ys2}, ys, h))

def keep.inv(
  -A: Data, ok: Bool, +x: A, +y: A, h: {Dn.keep(A, ok, x) == Some{y} : Maybe<&2, A>},
  -G: Type, k: @hok: {ok == True{} : Bool} -> @he: {x == y : A} -> G
) -> G:
  match ok:
    case False{}:
      ns(A, G, y, h)
    case True{}:
      k({==}, some.inj(A, x, y, h))

# a U32 that is 0 is 0
def zero.eq(x: U32, +h: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  match x:
    case U32{w}:
      %Nm.word.eq(32n, w, Word.zero(32n), h) : {U32{w} == U32{_} : U32}
      {==}

# Words that fit
# --------------

def all0(n: Nat, w: Word(n), +h: {Dc.Wasm.word.is_all(False{}, n, w) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              Ls.ft({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, h)
            case False{}:
              %all0(p, t, h) : {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
              {==}

def fit.low.c(
  +q: Nat, +m: Nat, +hb: Bool, +t: Word(Nat.add(q, m)), +v: Word(1n+q), r: Maybe<&2, Word(q)>,
  +er: {Dc.Wasm.word.fit(q, Nat.add(q, m), t) == r : Maybe<&2, Word(q)>},
  h: {Dc.Wasm.word.con(q, hb, Dc.Wasm.word.fit(q, Nat.add(q, m), t)) == Some{v} : Maybe<&2, Word(1n+q)>},
  ih: @x: Word(q) -> @hx: {Dc.Wasm.word.fit(q, Nat.add(q, m), t) == Some{x} : Maybe<&2, Word(q)>} -> {Sd.Word.low(q, m, t) == x : Word(q)}
) -> {WCon{hb, Sd.Word.low(q, m, t)} == v : Word(1n+q)}:
  match r:
    case None{}:
      ns(Word(1n+q), {WCon{hb, Sd.Word.low(q, m, t)} == v : Word(1n+q)}, v,
        (%er : {Dc.Wasm.word.con(q, hb, _) == Some{v} : Maybe<&2, Word(1n+q)>}
         h))
    case Some{+x}:
      +ev = some.inj(Word(1n+q), WCon{hb, x}, v, (%er : {Dc.Wasm.word.con(q, hb, _) == Some{v} : Maybe<&2, Word(1n+q)>}
        h))
      %ev : {WCon{hb, Sd.Word.low(q, m, t)} == _ : Word(1n+q)}
      %ih(x, er) : {WCon{hb, Sd.Word.low(q, m, t)} == WCon{hb, _} : Word(1n+q)}
      {==}

# the low bits of a word that fits are the word that fit gives
def fit.low(k: Nat, +m: Nat, w: Word(Nat.add(k, m)), +v: Word(k), h: {Dc.Wasm.word.fit(k, Nat.add(k, m), w) == Some{v} : Maybe<&2, Word(k)>}) ->
  {Sd.Word.low(k, m, w) == v : Word(k)}:
  match k:
    case 0n:
      match v:
        case WNil{}:
          {==}
    case 1n+(+q):
      match w:
        case WCon{+hb, +t}:
          fit.low.c(q, m, hb, t, v, Dc.Wasm.word.fit(q, Nat.add(q, m), t), {==}, h, x => hx => fit.low(q, m, t, x, hx))

def keep0.inv(+n: Nat, b: Bool, +w: Word(n), +v: Word(0n),
  +eb: {Dc.Wasm.word.is_all(False{}, n, w) == b : Bool},
  h: {Dc.Wasm.keep(Word(0n), Dc.Wasm.word.is_all(False{}, n, w), WNil{}) == Some{v} : Maybe<&2, Word(0n)>}) ->
  {Word.zero(n) == w : Word(n)}:
  match b:
    case False{}:
      ns(Word(0n), {Word.zero(n) == w : Word(n)}, v, (%eb : {Dc.Wasm.keep(Word(0n), _, WNil{}) == Some{v} : Maybe<&2, Word(0n)>}
        h))
    case True{}:
      Equal.sym(Word(n), w, Word.zero(n), all0(n, w, eb))

def fit.pad.c(
  +q: Nat, +m: Nat, +hb: Bool, +t: Word(Nat.add(q, m)), +v: Word(1n+q), r: Maybe<&2, Word(q)>,
  +er: {Dc.Wasm.word.fit(q, Nat.add(q, m), t) == r : Maybe<&2, Word(q)>},
  h: {Dc.Wasm.word.con(q, hb, Dc.Wasm.word.fit(q, Nat.add(q, m), t)) == Some{v} : Maybe<&2, Word(1n+q)>},
  ih: @x: Word(q) -> @hx: {Dc.Wasm.word.fit(q, Nat.add(q, m), t) == Some{x} : Maybe<&2, Word(q)>} -> {Sd.Word.pad(q, m, x) == t : Word(Nat.add(q, m))}
) -> {Sd.Word.pad(1n+q, m, v) == WCon{hb, t} : Word(Nat.add(1n+q, m))}:
  match r:
    case None{}:
      ns(Word(1n+q), {Sd.Word.pad(1n+q, m, v) == WCon{hb, t} : Word(Nat.add(1n+q, m))}, v,
        (%er : {Dc.Wasm.word.con(q, hb, _) == Some{v} : Maybe<&2, Word(1n+q)>}
         h))
    case Some{+x}:
      +ev = some.inj(Word(1n+q), WCon{hb, x}, v, (%er : {Dc.Wasm.word.con(q, hb, _) == Some{v} : Maybe<&2, Word(1n+q)>}
        h))
      %ev : {Sd.Word.pad(1n+q, m, _) == WCon{hb, t} : Word(Nat.add(1n+q, m))}
      %ih(x, er) : {WCon{hb, Sd.Word.pad(q, m, x)} == WCon{hb, _} : Word(Nat.add(1n+q, m))}
      {==}

# a word that fits is its fit, padded
def fit.pad(k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), +v: Word(k), h: {Dc.Wasm.word.fit(k, Nat.add(k, m), w) == Some{v} : Maybe<&2, Word(k)>}) ->
  {Sd.Word.pad(k, m, v) == w : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      keep0.inv(m, Dc.Wasm.word.is_all(False{}, m, w), w, v, {==}, h)
    case 1n+(+q):
      match w:
        case WCon{+hb, +t}:
          fit.pad.c(q, m, hb, t, v, Dc.Wasm.word.fit(q, Nat.add(q, m), t), {==}, h, x => hx => fit.pad(q, m, t, x, hx))

# Types
# -----

def results.con(r: List<&2, Sx.Wasm.Valtype>, +x: Nat, +k: Nat, ih: R.Both({List.length(&2, Sx.Wasm.Valtype, r) == x : Nat}, R.ok.i32s(r)),
  hy: {1n+x == k : Nat}) -> R.Both({1n+List.length(&2, Sx.Wasm.Valtype, r) == k : Nat}, R.ok.i32s(r)):
  (e1, o1) = ih
  (Equal.trans(Nat, 1n+List.length(&2, Sx.Wasm.Valtype, r), 1n+x, k, Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Sx.Wasm.Valtype, r), x, e1), hy), o1)

# i32 types, of their number
def results.inv(ts: List<&2, Sx.Wasm.Valtype>, +k: Nat, h: {Dn.results(ts) == Some{k} : Maybe<&2, Nat>}) ->
  R.Both({List.length(&2, Sx.Wasm.Valtype, ts) == k : Nat}, R.ok.i32s(ts)):
  match ts:
    case Nil{}:
      (some.inj(Nat, 0n, k, h), Unit{})
    case Con{t, +r}:
      match t:
        case Sx.Wasm.Valtype.num{nt}:
          match nt:
            case Sx.Wasm.Numtype.i32{}:
              map.inv(Nat, Nat, n => 1n+n, Dn.results(r), k, h,
                R.Both({1n+List.length(&2, Sx.Wasm.Valtype, r) == k : Nat}, R.ok.i32s(r)),
                x => hx => hy => results.con(r, x, k, results.inv(r, x, hx), hy))
            case Sx.Wasm.Numtype.i64{}:
              ns(Nat, R.Both({List.length(&2, Sx.Wasm.Valtype, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, r}) == k : Nat}, Empty), k, h)
            case Sx.Wasm.Numtype.f32{}:
              ns(Nat, R.Both({List.length(&2, Sx.Wasm.Valtype, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, r}) == k : Nat}, Empty), k, h)
            case Sx.Wasm.Numtype.f64{}:
              ns(Nat, R.Both({List.length(&2, Sx.Wasm.Valtype, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, r}) == k : Nat}, Empty), k, h)
        case Sx.Wasm.Valtype.v128{}:
          ns(Nat, R.Both({List.length(&2, Sx.Wasm.Valtype, Con{Sx.Wasm.Valtype.v128{}, r}) == k : Nat}, Empty), k, h)
        case Sx.Wasm.Valtype.ref{nl, ht}:
          ns(Nat, R.Both({List.length(&2, Sx.Wasm.Valtype, Con{Sx.Wasm.Valtype.ref{nl, ht}, r}) == k : Nat}, Empty), k, h)

def functype.fin(+ps: List<&2, Sx.Wasm.Valtype>, +rs: List<&2, Sx.Wasm.Valtype>, +p: Nat, +q: Nat, +y: Old.Wasm.Type,
  ip: R.Both({List.length(&2, Sx.Wasm.Valtype, ps) == p : Nat}, R.ok.i32s(ps)),
  iq: R.Both({List.length(&2, Sx.Wasm.Valtype, rs) == q : Nat}, R.ok.i32s(rs)), hy: {Old.Wasm.Type{p, q} == y : Old.Wasm.Type}) ->
  R.Both({R.old.functype(Sx.Wasm.Functype{ps, rs}) == y : Old.Wasm.Type}, H.ok.functype(Sx.Wasm.Functype{ps, rs})):
  (e1, o1) = ip
  (e2, o2) = iq
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, ps), p, e1) :
    R.Both({Old.Wasm.Type{_, List.length(&2, Sx.Wasm.Valtype, rs)} == y : Old.Wasm.Type}, R.Both(R.ok.i32s(ps), R.ok.i32s(rs)))
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, rs), q, e2) :
    R.Both({Old.Wasm.Type{p, _} == y : Old.Wasm.Type}, R.Both(R.ok.i32s(ps), R.ok.i32s(rs)))
  (hy, (o1, o2))

def ftg(+t: Sx.Wasm.Functype, +y: Old.Wasm.Type) -> Type:
  R.Both({R.old.functype(t) == y : Old.Wasm.Type}, H.ok.functype(t))

def functype.inv(t: Sx.Wasm.Functype, +y: Old.Wasm.Type, h: {Dn.functype(t) == Some{y} : Maybe<&2, Old.Wasm.Type>}) ->
  R.Both({R.old.functype(t) == y : Old.Wasm.Type}, H.ok.functype(t)):
  match t:
    case Sx.Wasm.Functype{+ps, +rs}:
      bind.inv(Nat, Old.Wasm.Type, Dn.results(ps), p => Maybe.map(&2, Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, Dn.results(rs)), y, h, ftg(Sx.Wasm.Functype{ps, rs}, y),
        p => hp => hy => map.inv(Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, Dn.results(rs), y, hy, ftg(Sx.Wasm.Functype{ps, rs}, y),
          q => hq => hy2 => functype.fin(ps, rs, p, q, y, results.inv(ps, p, hp), results.inv(rs, q, hq), hy2)))

def tsg(+ts: List<&2, Sx.Wasm.Functype>, +ys: List<&2, Old.Wasm.Type>) -> Type:
  R.Both({R.old.types(ts) == ys : List<&2, Old.Wasm.Type>}, H.ok.types(ts))

def types.fin(+t: Sx.Wasm.Functype, +r: List<&2, Sx.Wasm.Functype>, +y: Old.Wasm.Type, +ys2: List<&2, Old.Wasm.Type>, +ys: List<&2, Old.Wasm.Type>,
  it: ftg(t, y), ir: tsg(r, ys2), he: {Con{y, ys2} == ys : List<&2, Old.Wasm.Type>}) -> tsg(Con{t, r}, ys):
  (e1, o1) = it
  (e2, o2) = ir
  %Equal.sym(Old.Wasm.Type, R.old.functype(t), y, e1) : R.Both({Con{_, R.old.types(r)} == ys : List<&2, Old.Wasm.Type>}, H.ok.types(Con{t, r}))
  %Equal.sym(List<&2, Old.Wasm.Type>, R.old.types(r), ys2, e2) : R.Both({Con{y, _} == ys : List<&2, Old.Wasm.Type>}, H.ok.types(Con{t, r}))
  (he, (o1, o2))

# the types that Down takes are of i32s, and Down gives their old types
def types.inv(ts: List<&2, Sx.Wasm.Functype>, +ys: List<&2, Old.Wasm.Type>,
  h: {Dn.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Dn.functype, ts) == Some{ys} : Maybe<&2, List<&2, Old.Wasm.Type>>}) -> tsg(ts, ys):
  match ts:
    case Nil{}:
      (some.inj(List<&2, Old.Wasm.Type>, Nil{}, ys, h), Unit{})
    case Con{+t, +r}:
      cons.inv(Old.Wasm.Type, Dn.functype(t), Dn.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Dn.functype, r), ys, h, tsg(Con{t, r}, ys),
        y => ys2 => ha => hb => he => types.fin(t, r, y, ys2, ys, functype.inv(t, y, ha), types.inv(r, ys2, hb), he))

# Instructions
# ------------

def bg(+op: Sx.Wasm.Binop, +o: Old.Wasm.Op) -> Type:
  R.Both({R.old.binop(op) == o : Old.Wasm.Op}, R.ok.binop(op))

def binop.inv(op: Sx.Wasm.Binop, +o: Old.Wasm.Op, h: {Dn.binop(op) == Some{o} : Maybe<&2, Old.Wasm.Op>}) -> bg(op, o):
  match op:
    case Sx.Wasm.Binop.add{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.add{}, o, h), Unit{})
    case Sx.Wasm.Binop.sub{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.sub{}, o, h), Unit{})
    case Sx.Wasm.Binop.and{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.and{}, o, h), Unit{})
    case Sx.Wasm.Binop.or{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.or{}, o, h), Unit{})
    case Sx.Wasm.Binop.shl{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.shl{}, o, h), Unit{})
    case Sx.Wasm.Binop.shr{s}:
      match s:
        case False{}:
          (some.inj(Old.Wasm.Op, Old.Wasm.Op.shr_u{}, o, h), Unit{})
        case True{}:
          ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.shr{True{}}, o), o, h)
    case Sx.Wasm.Binop.mul{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.mul{}, o), o, h)
    case Sx.Wasm.Binop.div{+s}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.div{s}, o), o, h)
    case Sx.Wasm.Binop.rem{+s}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.rem{s}, o), o, h)
    case Sx.Wasm.Binop.xor{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.xor{}, o), o, h)
    case Sx.Wasm.Binop.rotl{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.rotl{}, o), o, h)
    case Sx.Wasm.Binop.rotr{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.rotr{}, o), o, h)
    case Sx.Wasm.Binop.fdiv{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.fdiv{}, o), o, h)
    case Sx.Wasm.Binop.min{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.min{}, o), o, h)
    case Sx.Wasm.Binop.max{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.max{}, o), o, h)
    case Sx.Wasm.Binop.copysign{}:
      ns(Old.Wasm.Op, bg(Sx.Wasm.Binop.copysign{}, o), o, h)

def rg(+op: Sx.Wasm.Relop, +o: Old.Wasm.Op) -> Type:
  R.Both({R.old.relop(op) == o : Old.Wasm.Op}, R.ok.relop(op))

def relop.inv(op: Sx.Wasm.Relop, +o: Old.Wasm.Op, h: {Dn.relop(op) == Some{o} : Maybe<&2, Old.Wasm.Op>}) -> rg(op, o):
  match op:
    case Sx.Wasm.Relop.eq{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.eq{}, o, h), Unit{})
    case Sx.Wasm.Relop.ne{}:
      (some.inj(Old.Wasm.Op, Old.Wasm.Op.ne{}, o, h), Unit{})
    case Sx.Wasm.Relop.lt{s}:
      match s:
        case False{}:
          (some.inj(Old.Wasm.Op, Old.Wasm.Op.lt_u{}, o, h), Unit{})
        case True{}:
          ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.lt{True{}}, o), o, h)
    case Sx.Wasm.Relop.gt{s}:
      match s:
        case False{}:
          (some.inj(Old.Wasm.Op, Old.Wasm.Op.gt_u{}, o, h), Unit{})
        case True{}:
          ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.gt{True{}}, o), o, h)
    case Sx.Wasm.Relop.le{s}:
      match s:
        case False{}:
          (some.inj(Old.Wasm.Op, Old.Wasm.Op.le_u{}, o, h), Unit{})
        case True{}:
          ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.le{True{}}, o), o, h)
    case Sx.Wasm.Relop.ge{s}:
      match s:
        case False{}:
          (some.inj(Old.Wasm.Op, Old.Wasm.Op.ge_u{}, o, h), Unit{})
        case True{}:
          ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.ge{True{}}, o), o, h)
    case Sx.Wasm.Relop.flt{}:
      ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.flt{}, o), o, h)
    case Sx.Wasm.Relop.fgt{}:
      ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.fgt{}, o), o, h)
    case Sx.Wasm.Relop.fle{}:
      ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.fle{}, o), o, h)
    case Sx.Wasm.Relop.fge{}:
      ns(Old.Wasm.Op, rg(Sx.Wasm.Relop.fge{}, o), o, h)

def mg(+x: U32, +o: Word(64n), +off: U32) -> Type:
  R.Both({Ex.Wasm.u32(o) == off : U32}, {x == 0 : U32})

def off.inv(
  okb: Bool, w: Maybe<&2, Word(32n)>, +x: U32, +al: U32, +o: Word(64n), +max: U32,
  +eok: {Bool.and(U32.is_zero(x), U32.is_le(al, max)) == okb : Bool}, +ew: {Dc.Wasm.word.fit(32n, 64n, o) == w : Maybe<&2, Word(32n)>},
  +off: U32, h: {Dn.memarg(Sx.Wasm.Memarg{x, al, o}, max) == Some{off} : Maybe<&2, U32>}
) -> mg(x, o, off):
  match okb:
    case False{}:
      ns(U32, mg(x, o, off), off, (%eok : {Dn.offset(_, Dc.Wasm.word.fit(32n, 64n, o)) == Some{off} : Maybe<&2, U32>}
        h))
    case True{}:
      match w:
        case None{}:
          ns(U32, mg(x, o, off), off, (%ew : {Dn.offset(True{}, _) == Some{off} : Maybe<&2, U32>}
            (%eok : {Dn.offset(_, Dc.Wasm.word.fit(32n, 64n, o)) == Some{off} : Maybe<&2, U32>}
              h)))
        case Some{+v}:
          +h3 : {Dn.offset(True{}, Some{v}) == Some{off} : Maybe<&2, U32>} = (%ew : {Dn.offset(True{}, _) == Some{off} : Maybe<&2, U32>}
            (%eok : {Dn.offset(_, Dc.Wasm.word.fit(32n, 64n, o)) == Some{off} : Maybe<&2, U32>}
              h))
          +el = Equal.cong(Word(32n), U32, z => U32{z}, Sd.Word.low(32n, 32n, o), v, fit.low(32n, 32n, o, v, ew))
          (Equal.trans(U32, Ex.Wasm.u32(o), U32{v}, off, el, some.inj(U32, U32{v}, off, h3)),
            zero.eq(x, Nm.and.l(U32.is_zero(x), U32.is_le(al, max), eok)))

def memarg.inv(+x: U32, +al: U32, +o: Word(64n), +max: U32, +off: U32, h: {Dn.memarg(Sx.Wasm.Memarg{x, al, o}, max) == Some{off} : Maybe<&2, U32>}) ->
  mg(x, o, off):
  off.inv(Bool.and(U32.is_zero(x), U32.is_le(al, max)), Dc.Wasm.word.fit(32n, 64n, o), x, al, o, max, {==}, {==}, off, h)

def mfin(-f: U32 -> Old.Wasm.Instr, +o: Word(64n), +off: U32, +oi: Old.Wasm.Instr, +x: U32, -P: Data, pk: P, mi: mg(x, o, off),
  hy: {f(off) == oi : Old.Wasm.Instr}) -> R.Both({f(Ex.Wasm.u32(o)) == oi : Old.Wasm.Instr}, R.Both(P, {x == 0 : U32})):
  (e1, ex) = mi
  (Equal.trans(Old.Wasm.Instr, f(Ex.Wasm.u32(o)), f(off), oi, Equal.cong(U32, Old.Wasm.Instr, f, Ex.Wasm.u32(o), off, e1), hy), (pk, ex))

def ig(+i: Sx.Wasm.Instr, +oi: Old.Wasm.Instr) -> Type:
  R.Both({R.old.instr(i) == oi : Old.Wasm.Instr}, R.ok.instr(i))

def load.inv(pack: Maybe<&2, Sx.Wasm.Pack>, +x: U32, +al: U32, +o: Word(64n), +oi: Old.Wasm.Instr,
  h: {Dn.load(pack, Sx.Wasm.Memarg{x, al, o}) == Some{oi} : Maybe<&2, Old.Wasm.Instr>}) -> ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{x, al, o}}, oi):
  match pack:
    case None{}:
      map.inv(U32, Old.Wasm.Instr, z => Old.Wasm.Instr.load{z}, Dn.memarg(Sx.Wasm.Memarg{x, al, o}, 2), oi, h,
        ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, al, o}}, oi),
        off => hoff => hy => mfin(z => Old.Wasm.Instr.load{z}, o, off, oi, x, Unit, Unit{}, memarg.inv(x, al, o, 2, off, hoff), hy))
    case Some{pk}:
      match pk:
        case Sx.Wasm.Pack{k, s}:
          match k:
            case 0n:
              ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
            case 1n+k1:
              match k1:
                case 0n:
                  ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                case 1n+k2:
                  match k2:
                    case 0n:
                      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                    case 1n+k3:
                      match k3:
                        case 0n:
                          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                        case 1n+k4:
                          match k4:
                            case 0n:
                              ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                            case 1n+k5:
                              match k5:
                                case 0n:
                                  ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                case 1n+k6:
                                  match k6:
                                    case 0n:
                                      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                    case 1n+k7:
                                      match k7:
                                        case 0n:
                                          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                        case 1n+k8:
                                          match k8:
                                            case 0n:
                                              match s:
                                                case True{}:
                                                  ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, True{}}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                                case False{}:
                                                  map.inv(U32, Old.Wasm.Instr, z => Old.Wasm.Instr.load8_u{z}, Dn.memarg(Sx.Wasm.Memarg{x, al, o}, 0), oi, h,
                                                    ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, al, o}}, oi),
                                                    off => hoff => hy => mfin(z => Old.Wasm.Instr.load8_u{z}, o, off, oi, x, R.Both({8n == 8n : Nat}, R.T(True{})), ({==}, Unit{}), memarg.inv(x, al, o, 0, off, hoff), hy))
                                            case 1n+k9:
                                              ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{k, s}}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)

def store.inv(bits: Maybe<&2, Nat>, +x: U32, +al: U32, +o: Word(64n), +oi: Old.Wasm.Instr,
  h: {Dn.store(bits, Sx.Wasm.Memarg{x, al, o}) == Some{oi} : Maybe<&2, Old.Wasm.Instr>}) -> ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, bits, Sx.Wasm.Memarg{x, al, o}}, oi):
  match bits:
    case None{}:
      map.inv(U32, Old.Wasm.Instr, z => Old.Wasm.Instr.store{z}, Dn.memarg(Sx.Wasm.Memarg{x, al, o}, 2), oi, h,
        ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, al, o}}, oi),
        off => hoff => hy => mfin(z => Old.Wasm.Instr.store{z}, o, off, oi, x, Unit, Unit{}, memarg.inv(x, al, o, 2, off, hoff), hy))
    case Some{k}:
      match k:
        case 0n:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
        case 1n+k1:
          match k1:
            case 0n:
              ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
            case 1n+k2:
              match k2:
                case 0n:
                  ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                case 1n+k3:
                  match k3:
                    case 0n:
                      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                    case 1n+k4:
                      match k4:
                        case 0n:
                          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                        case 1n+k5:
                          match k5:
                            case 0n:
                              ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                            case 1n+k6:
                              match k6:
                                case 0n:
                                  ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                case 1n+k7:
                                  match k7:
                                    case 0n:
                                      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)
                                    case 1n+k8:
                                      match k8:
                                        case 0n:
                                          map.inv(U32, Old.Wasm.Instr, z => Old.Wasm.Instr.store8{z}, Dn.memarg(Sx.Wasm.Memarg{x, al, o}, 0), oi, h,
                                            ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, al, o}}, oi),
                                            off => hoff => hy => mfin(z => Old.Wasm.Instr.store8{z}, o, off, oi, x, {8n == 8n : Nat}, {==}, memarg.inv(x, al, o, 0, off, hoff), hy))
                                        case 1n+k9:
                                          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{k}, Sx.Wasm.Memarg{x, al, o}}, oi), oi, h)

def opfin(+a: Old.Wasm.Op, +z: Old.Wasm.Op, +oi: Old.Wasm.Instr, -P: Data, ib: R.Both({a == z : Old.Wasm.Op}, P),
  hy: {Old.Wasm.Instr.op{z} == oi : Old.Wasm.Instr}) -> R.Both({Old.Wasm.Instr.op{a} == oi : Old.Wasm.Instr}, P):
  (e1, p) = ib
  (Equal.trans(Old.Wasm.Instr, Old.Wasm.Instr.op{a}, Old.Wasm.Instr.op{z}, oi, Equal.cong(Old.Wasm.Op, Old.Wasm.Instr, u => Old.Wasm.Instr.op{u}, a, z, e1), hy), p)

# an instruction, not a block or a loop, that Down takes
def instr.inv(i: Sx.Wasm.Instr, +oi: Old.Wasm.Instr, h: {Dn.instr(i) == Some{oi} : Maybe<&2, Old.Wasm.Instr>}) -> ig(i, oi):
  match i:
    case Sx.Wasm.Instr.const{+v}:
      match v:
        case Sx.Wasm.Value.i32{+m}:
          (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.const{m}, oi, h), Unit{})
        case Sx.Wasm.Value.i64{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{z}}, oi), oi, h)
        case Sx.Wasm.Value.f32{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{z}}, oi), oi, h)
        case Sx.Wasm.Value.f64{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{z}}, oi), oi, h)
        case Sx.Wasm.Value.v128{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{z}}, oi), oi, h)
        case Sx.Wasm.Value.null{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.null{z}}, oi), oi, h)
        case Sx.Wasm.Value.func{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.func{z}}, oi), oi, h)
        case Sx.Wasm.Value.exn{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{z}}, oi), oi, h)
        case Sx.Wasm.Value.extern{+z}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{z}}, oi), oi, h)
    case Sx.Wasm.Instr.unop{+t, +op}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.unop{t, op}, oi), oi, h)
    case Sx.Wasm.Instr.binop{+t, +op}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          map.inv(Old.Wasm.Op, Old.Wasm.Instr, z => Old.Wasm.Instr.op{z}, Dn.binop(op), oi, h, ig(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, op}, oi),
            z => hz => hy => opfin(R.old.binop(op), z, oi, R.ok.binop(op), binop.inv(op, z, hz), hy))
        case Sx.Wasm.Numtype.i64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, op}, oi), oi, h)
        case Sx.Wasm.Numtype.f32{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, op}, oi), oi, h)
        case Sx.Wasm.Numtype.f64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, op}, oi), oi, h)
    case Sx.Wasm.Instr.eqz{+t}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.eqz{}, oi, h), Unit{})
        case Sx.Wasm.Numtype.i64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, oi), oi, h)
        case Sx.Wasm.Numtype.f32{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.f32{}}, oi), oi, h)
        case Sx.Wasm.Numtype.f64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.f64{}}, oi), oi, h)
    case Sx.Wasm.Instr.relop{+t, +op}:
      match t:
        case Sx.Wasm.Numtype.i32{}:
          map.inv(Old.Wasm.Op, Old.Wasm.Instr, z => Old.Wasm.Instr.op{z}, Dn.relop(op), oi, h, ig(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, op}, oi),
            z => hz => hy => opfin(R.old.relop(op), z, oi, R.ok.relop(op), relop.inv(op, z, hz), hy))
        case Sx.Wasm.Numtype.i64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, op}, oi), oi, h)
        case Sx.Wasm.Numtype.f32{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, op}, oi), oi, h)
        case Sx.Wasm.Numtype.f64{}:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, op}, oi), oi, h)
    case Sx.Wasm.Instr.cvtop{+to, +op, +fr}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.cvtop{to, op, fr}, oi), oi, h)
    case Sx.Wasm.Instr.vec{+op}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.vec{op}, oi), oi, h)
    case Sx.Wasm.Instr.ref_null{+ht}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.ref_null{ht}, oi), oi, h)
    case Sx.Wasm.Instr.ref_is_null{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.ref_is_null{}, oi), oi, h)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.ref_as_non_null{}, oi), oi, h)
    case Sx.Wasm.Instr.ref_func{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.ref_func{x}, oi), oi, h)
    case Sx.Wasm.Instr.nop{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.nop{}, oi), oi, h)
    case Sx.Wasm.Instr.unreachable{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.unreachable{}, oi), oi, h)
    case Sx.Wasm.Instr.drop{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.drop{}, oi), oi, h)
    case Sx.Wasm.Instr.select{+t}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.select{t}, oi), oi, h)
    case Sx.Wasm.Instr.local_get{+x}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.local_get{x}, oi, h), Unit{})
    case Sx.Wasm.Instr.local_set{+x}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.local_set{x}, oi, h), Unit{})
    case Sx.Wasm.Instr.local_tee{+x}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.local_tee{x}, oi, h), Unit{})
    case Sx.Wasm.Instr.global_get{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.global_get{x}, oi), oi, h)
    case Sx.Wasm.Instr.global_set{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.global_set{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_get{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_get{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_set{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_set{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_size{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_size{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_grow{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_grow{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_fill{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_fill{x}, oi), oi, h)
    case Sx.Wasm.Instr.table_copy{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_copy{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.table_init{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.table_init{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.elem_drop{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.elem_drop{x}, oi), oi, h)
    case Sx.Wasm.Instr.load{+t, +pack, +ma}:
      match t ma:
        case Sx.Wasm.Numtype.i32{} Sx.Wasm.Memarg{+x, +al, +o}:
          load.inv(pack, x, al, o, oi, h)
        case Sx.Wasm.Numtype.i64{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, pack, ma}, oi), oi, h)
        case Sx.Wasm.Numtype.f32{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.f32{}, pack, ma}, oi), oi, h)
        case Sx.Wasm.Numtype.f64{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.load{Sx.Wasm.Numtype.f64{}, pack, ma}, oi), oi, h)
    case Sx.Wasm.Instr.store{+t, +bits, +ma}:
      match t ma:
        case Sx.Wasm.Numtype.i32{} Sx.Wasm.Memarg{+x, +al, +o}:
          store.inv(bits, x, al, o, oi, h)
        case Sx.Wasm.Numtype.i64{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, bits, ma}, oi), oi, h)
        case Sx.Wasm.Numtype.f32{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.f32{}, bits, ma}, oi), oi, h)
        case Sx.Wasm.Numtype.f64{} _:
          ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.store{Sx.Wasm.Numtype.f64{}, bits, ma}, oi), oi, h)
    case Sx.Wasm.Instr.vload{+how, +ma}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.vload{how, ma}, oi), oi, h)
    case Sx.Wasm.Instr.vload_lane{+k, +ma, +l}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.vload_lane{k, ma, l}, oi), oi, h)
    case Sx.Wasm.Instr.vstore{+ma}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.vstore{ma}, oi), oi, h)
    case Sx.Wasm.Instr.vstore_lane{+k, +ma, +l}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.vstore_lane{k, ma, l}, oi), oi, h)
    case Sx.Wasm.Instr.memory_size{+x}:
      keep.inv(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_size{}, oi, h, ig(Sx.Wasm.Instr.memory_size{x}, oi), hok => he => (he, zero.eq(x, hok)))
    case Sx.Wasm.Instr.memory_grow{+x}:
      keep.inv(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_grow{}, oi, h, ig(Sx.Wasm.Instr.memory_grow{x}, oi), hok => he => (he, zero.eq(x, hok)))
    case Sx.Wasm.Instr.memory_fill{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.memory_fill{x}, oi), oi, h)
    case Sx.Wasm.Instr.memory_copy{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.memory_copy{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.memory_init{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.memory_init{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.data_drop{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.data_drop{x}, oi), oi, h)
    case Sx.Wasm.Instr.block{+bt, +body}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.block{bt, body}, oi), oi, h)
    case Sx.Wasm.Instr.loop{+bt, +body}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.loop{bt, body}, oi), oi, h)
    case Sx.Wasm.Instr.if{+bt, +th, +el}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.if{bt, th, el}, oi), oi, h)
    case Sx.Wasm.Instr.try_table{+bt, +cs, +body}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.try_table{bt, cs, body}, oi), oi, h)
    case Sx.Wasm.Instr.br{+l}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.br{l}, oi, h), Unit{})
    case Sx.Wasm.Instr.br_if{+l}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.br_if{l}, oi, h), Unit{})
    case Sx.Wasm.Instr.br_table{+ls, +d}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.br_table{ls, d}, oi, h), Unit{})
    case Sx.Wasm.Instr.br_on_null{+l}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.br_on_null{l}, oi), oi, h)
    case Sx.Wasm.Instr.br_on_non_null{+l}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.br_on_non_null{l}, oi), oi, h)
    case Sx.Wasm.Instr.return{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.return{}, oi), oi, h)
    case Sx.Wasm.Instr.call{+x}:
      (some.inj(Old.Wasm.Instr, Old.Wasm.Instr.call{x}, oi, h), Unit{})
    case Sx.Wasm.Instr.call_ref{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.call_ref{x}, oi), oi, h)
    case Sx.Wasm.Instr.call_indirect{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.call_indirect{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.return_call{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.return_call{x}, oi), oi, h)
    case Sx.Wasm.Instr.return_call_ref{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.return_call_ref{x}, oi), oi, h)
    case Sx.Wasm.Instr.return_call_indirect{+x, +y}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.return_call_indirect{x, y}, oi), oi, h)
    case Sx.Wasm.Instr.throw{+x}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.throw{x}, oi), oi, h)
    case Sx.Wasm.Instr.throw_ref{}:
      ns(Old.Wasm.Instr, ig(Sx.Wasm.Instr.throw_ref{}, oi), oi, h)

def btg(+bt: Sx.Wasm.Blocktype, +t: Old.Wasm.Blocktype) -> Type:
  R.Both({R.old.blocktype(bt) == t : Old.Wasm.Blocktype}, R.ok.blocktype(bt))

def blocktype.inv(bt: Sx.Wasm.Blocktype, +t: Old.Wasm.Blocktype, h: {Dn.blocktype(bt) == Some{t} : Maybe<&2, Old.Wasm.Blocktype>}) -> btg(bt, t):
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      (some.inj(Old.Wasm.Blocktype, Old.Wasm.Blocktype.empty{}, t, h), Unit{})
    case Sx.Wasm.Blocktype.index{+x}:
      (some.inj(Old.Wasm.Blocktype, Old.Wasm.Blocktype.index{x}, t, h), Unit{})
    case Sx.Wasm.Blocktype.value{v}:
      match v:
        case Sx.Wasm.Valtype.num{nt}:
          match nt:
            case Sx.Wasm.Numtype.i32{}:
              (some.inj(Old.Wasm.Blocktype, Old.Wasm.Blocktype.i32{}, t, h), Unit{})
            case Sx.Wasm.Numtype.i64{}:
              ns(Old.Wasm.Blocktype, btg(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}, t), t, h)
            case Sx.Wasm.Numtype.f32{}:
              ns(Old.Wasm.Blocktype, btg(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}, t), t, h)
            case Sx.Wasm.Numtype.f64{}:
              ns(Old.Wasm.Blocktype, btg(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}, t), t, h)
        case Sx.Wasm.Valtype.v128{}:
          ns(Old.Wasm.Blocktype, btg(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.v128{}}, t), t, h)
        case Sx.Wasm.Valtype.ref{+nl, +ht}:
          ns(Old.Wasm.Blocktype, btg(Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.ref{nl, ht}}, t), t, h)

def block.inv(
  +loop: Bool, mbt: Maybe<&2, Old.Wasm.Blocktype>, mb: Maybe<&2, List<&2, Old.Wasm.Instr>>, +oi: Old.Wasm.Instr,
  h: {Dn.block(loop, mbt, mb) == Some{oi} : Maybe<&2, Old.Wasm.Instr>}, -G: Type,
  k: @+t: Old.Wasm.Blocktype -> @+b: List<&2, Old.Wasm.Instr> -> @ht: {mbt == Some{t} : Maybe<&2, Old.Wasm.Blocktype>} ->
    @hb: {mb == Some{b} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> @hc: {Old.Wasm.decode.closed(loop, t, b) == oi : Old.Wasm.Instr} -> G
) -> G:
  match mbt:
    case None{}:
      ns(Old.Wasm.Instr, G, oi, h)
    case Some{+t}:
      match mb:
        case None{}:
          ns(Old.Wasm.Instr, G, oi, h)
        case Some{+b}:
          k(t, b, {==}, {==}, some.inj(Old.Wasm.Instr, Old.Wasm.decode.closed(loop, t, b), oi, h))

def isg(+xs: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>) -> Type:
  R.Both({R.old.instrs(xs) == oxs : List<&2, Old.Wasm.Instr>}, R.ok.instrs(xs))

def blk.fin(
  +loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>, +t: Old.Wasm.Blocktype,
  +b: List<&2, Old.Wasm.Instr>, +y: Old.Wasm.Instr, +ys2: List<&2, Old.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  ibt: btg(bt, t), ib: isg(body, b), ir: isg(rest, ys2), hc: {Old.Wasm.decode.closed(loop, t, b) == y : Old.Wasm.Instr},
  he: {Con{y, ys2} == oxs : List<&2, Old.Wasm.Instr>}
) -> R.Both({Con{Old.Wasm.decode.closed(loop, R.old.blocktype(bt), R.old.instrs(body)), R.old.instrs(rest)} == oxs : List<&2, Old.Wasm.Instr>},
    R.Both(R.ok.blocktype(bt), R.Both(R.ok.instrs(body), R.ok.instrs(rest)))):
  (e1, o1) = ibt
  (e2, o2) = ib
  (e3, o3) = ir
  %Equal.sym(Old.Wasm.Blocktype, R.old.blocktype(bt), t, e1) :
    R.Both({Con{Old.Wasm.decode.closed(loop, _, R.old.instrs(body)), R.old.instrs(rest)} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.blocktype(bt), R.Both(R.ok.instrs(body), R.ok.instrs(rest))))
  %Equal.sym(List<&2, Old.Wasm.Instr>, R.old.instrs(body), b, e2) :
    R.Both({Con{Old.Wasm.decode.closed(loop, t, _), R.old.instrs(rest)} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.blocktype(bt), R.Both(R.ok.instrs(body), R.ok.instrs(rest))))
  %Equal.sym(List<&2, Old.Wasm.Instr>, R.old.instrs(rest), ys2, e3) :
    R.Both({Con{Old.Wasm.decode.closed(loop, t, b), _} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.blocktype(bt), R.Both(R.ok.instrs(body), R.ok.instrs(rest))))
  %Equal.sym(Old.Wasm.Instr, Old.Wasm.decode.closed(loop, t, b), y, hc) :
    R.Both({Con{_, ys2} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.blocktype(bt), R.Both(R.ok.instrs(body), R.ok.instrs(rest))))
  (he, (o1, (o2, o3)))

def con.fin(
  +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +y: Old.Wasm.Instr, +ys2: List<&2, Old.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  ii: ig(i, y), ir: isg(rest, ys2), he: {Con{y, ys2} == oxs : List<&2, Old.Wasm.Instr>}
) -> R.Both({Con{R.old.instr(i), R.old.instrs(rest)} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.instr(i), R.ok.instrs(rest))):
  (e1, o1) = ii
  (e2, o2) = ir
  %Equal.sym(Old.Wasm.Instr, R.old.instr(i), y, e1) : R.Both({Con{_, R.old.instrs(rest)} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.instr(i), R.ok.instrs(rest)))
  %Equal.sym(List<&2, Old.Wasm.Instr>, R.old.instrs(rest), ys2, e2) : R.Both({Con{y, _} == oxs : List<&2, Old.Wasm.Instr>}, R.Both(R.ok.instr(i), R.ok.instrs(rest)))
  (he, (o1, o2))

# the code that Down takes is in the subset, and Down gives its old code
def instrs.inv(xs: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  h: {Dn.instrs(xs) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>}) -> isg(xs, oxs):
  match xs:
    case Nil{}:
      (some.inj(List<&2, Old.Wasm.Instr>, Nil{}, oxs, h), Unit{})
    case Con{x, +rest}:
      match x:
        case Sx.Wasm.Instr.const{+v}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.const{v}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.const{v}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.const{v}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.const{v}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.unop{+t, +op}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.unop{t, op}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.unop{t, op}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.unop{t, op}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.unop{t, op}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.binop{+t, +op}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.binop{t, op}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.binop{t, op}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.binop{t, op}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.binop{t, op}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.eqz{+t}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.eqz{t}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.eqz{t}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.eqz{t}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.eqz{t}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.relop{+t, +op}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.relop{t, op}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.relop{t, op}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.relop{t, op}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.relop{t, op}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.cvtop{+to, +op, +fr}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.cvtop{to, op, fr}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.cvtop{to, op, fr}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.cvtop{to, op, fr}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.cvtop{to, op, fr}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.vec{+op}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.vec{op}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.vec{op}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.vec{op}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.vec{op}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.ref_null{+ht}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.ref_null{ht}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.ref_null{ht}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.ref_null{ht}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.ref_null{ht}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.ref_is_null{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.ref_is_null{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.ref_is_null{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.ref_is_null{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.ref_is_null{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.ref_as_non_null{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.ref_as_non_null{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.ref_as_non_null{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.ref_as_non_null{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.ref_as_non_null{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.ref_func{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.ref_func{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.ref_func{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.ref_func{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.ref_func{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.nop{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.nop{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.nop{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.nop{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.nop{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.unreachable{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.unreachable{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.unreachable{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.unreachable{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.unreachable{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.drop{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.drop{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.drop{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.drop{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.drop{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.select{+t}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.select{t}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.select{t}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.select{t}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.select{t}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.local_get{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.local_get{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.local_get{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.local_get{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.local_get{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.local_set{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.local_set{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.local_set{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.local_set{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.local_set{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.local_tee{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.local_tee{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.local_tee{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.local_tee{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.local_tee{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.global_get{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.global_get{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.global_get{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.global_get{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.global_get{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.global_set{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.global_set{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.global_set{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.global_set{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.global_set{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_get{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_get{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_get{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_get{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_get{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_set{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_set{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_set{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_set{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_set{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_size{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_size{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_size{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_size{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_size{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_grow{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_grow{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_grow{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_grow{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_grow{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_fill{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_fill{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_fill{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_fill{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_fill{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_copy{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_copy{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_copy{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_copy{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_copy{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.table_init{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.table_init{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.table_init{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.table_init{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.table_init{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.elem_drop{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.elem_drop{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.elem_drop{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.elem_drop{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.elem_drop{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.load{+t, +pack, +ma}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.load{t, pack, ma}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.load{t, pack, ma}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.load{t, pack, ma}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.load{t, pack, ma}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.store{+t, +bits, +ma}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.store{t, bits, ma}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.store{t, bits, ma}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.store{t, bits, ma}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.store{t, bits, ma}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.vload{+how, +ma}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.vload{how, ma}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.vload{how, ma}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.vload{how, ma}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.vload{how, ma}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.vload_lane{+k, +ma, +l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.vload_lane{k, ma, l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.vload_lane{k, ma, l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.vload_lane{k, ma, l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.vload_lane{k, ma, l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.vstore{+ma}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.vstore{ma}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.vstore{ma}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.vstore{ma}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.vstore{ma}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.vstore_lane{+k, +ma, +l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.vstore_lane{k, ma, l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.vstore_lane{k, ma, l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.vstore_lane{k, ma, l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.vstore_lane{k, ma, l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.memory_size{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.memory_size{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.memory_size{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.memory_size{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.memory_size{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.memory_grow{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.memory_grow{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.memory_grow{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.memory_grow{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.memory_grow{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.memory_fill{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.memory_fill{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.memory_fill{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.memory_fill{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.memory_fill{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.memory_copy{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.memory_copy{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.memory_copy{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.memory_copy{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.memory_copy{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.memory_init{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.memory_init{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.memory_init{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.memory_init{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.memory_init{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.data_drop{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.data_drop{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.data_drop{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.data_drop{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.data_drop{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.block{+bt, +body}:
          cons.inv(Old.Wasm.Instr, Dn.block(False{}, Dn.blocktype(bt), Dn.instrs(body)), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.block{bt, body}, rest}, oxs),
            yy => yss => ha => hb => he => block.inv(False{}, Dn.blocktype(bt), Dn.instrs(body), yy, ha, isg(Con{Sx.Wasm.Instr.block{bt, body}, rest}, oxs),
              t => b => ht => hbd => hc => blk.fin(False{}, bt, body, rest, t, b, yy, yss, oxs, blocktype.inv(bt, t, ht), instrs.inv(body, b, hbd),
                instrs.inv(rest, yss, hb), hc, he)))
        case Sx.Wasm.Instr.loop{+bt, +body}:
          cons.inv(Old.Wasm.Instr, Dn.block(True{}, Dn.blocktype(bt), Dn.instrs(body)), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.loop{bt, body}, rest}, oxs),
            yy => yss => ha => hb => he => block.inv(True{}, Dn.blocktype(bt), Dn.instrs(body), yy, ha, isg(Con{Sx.Wasm.Instr.loop{bt, body}, rest}, oxs),
              t => b => ht => hbd => hc => blk.fin(True{}, bt, body, rest, t, b, yy, yss, oxs, blocktype.inv(bt, t, ht), instrs.inv(body, b, hbd),
                instrs.inv(rest, yss, hb), hc, he)))
        case Sx.Wasm.Instr.if{+bt, +th, +el}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.if{bt, th, el}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.if{bt, th, el}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.if{bt, th, el}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.if{bt, th, el}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.try_table{+bt, +cs, +body}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.try_table{bt, cs, body}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.try_table{bt, cs, body}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.try_table{bt, cs, body}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.try_table{bt, cs, body}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.br{+l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.br{l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.br{l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.br{l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.br{l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.br_if{+l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.br_if{l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.br_if{l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.br_if{l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.br_if{l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.br_table{+ls, +d}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.br_table{ls, d}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.br_table{ls, d}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.br_table{ls, d}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.br_table{ls, d}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.br_on_null{+l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.br_on_null{l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.br_on_null{l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.br_on_null{l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.br_on_null{l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.br_on_non_null{+l}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.br_on_non_null{l}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.br_on_non_null{l}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.br_on_non_null{l}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.br_on_non_null{l}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.return{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.return{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.return{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.return{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.return{}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.call{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.call{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.call{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.call{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.call{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.call_ref{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.call_ref{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.call_ref{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.call_ref{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.call_ref{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.call_indirect{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.call_indirect{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.call_indirect{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.call_indirect{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.call_indirect{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.return_call{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.return_call{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.return_call{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.return_call{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.return_call{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.return_call_ref{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.return_call_ref{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.return_call_ref{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.return_call_ref{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.return_call_ref{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.return_call_indirect{+x, +y}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.return_call_indirect{x, y}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.return_call_indirect{x, y}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.return_call_indirect{x, y}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.return_call_indirect{x, y}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.throw{+x}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.throw{x}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.throw{x}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.throw{x}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.throw{x}, yy, ha), instrs.inv(rest, yss, hb), he))
        case Sx.Wasm.Instr.throw_ref{}:
          cons.inv(Old.Wasm.Instr, Dn.instr(Sx.Wasm.Instr.throw_ref{}), Dn.instrs(rest), oxs, h, isg(Con{Sx.Wasm.Instr.throw_ref{}, rest}, oxs),
            yy => yss => ha => hb => he => con.fin(Sx.Wasm.Instr.throw_ref{}, rest, yy, yss, oxs, instr.inv(Sx.Wasm.Instr.throw_ref{}, yy, ha), instrs.inv(rest, yss, hb), he))

# Functions
# ---------

def func.fin(+x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +n: Nat, +b: List<&2, Old.Wasm.Instr>, +of: Old.Wasm.Func,
  il: R.Both({List.length(&2, Sx.Wasm.Valtype, ls) == n : Nat}, R.ok.i32s(ls)), ib: isg(body, b),
  hy: {Old.Wasm.Func{x, n, b} == of : Old.Wasm.Func}) -> R.Both({R.old.func(Sx.Wasm.Func{x, ls, body}) == of : Old.Wasm.Func}, R.ok.func(Sx.Wasm.Func{x, ls, body})):
  (e1, o1) = il
  (e2, o2) = ib
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, ls), n, e1) :
    R.Both({Old.Wasm.Func{x, _, R.old.instrs(body)} == of : Old.Wasm.Func}, R.Both(R.ok.i32s(ls), R.ok.instrs(body)))
  %Equal.sym(List<&2, Old.Wasm.Instr>, R.old.instrs(body), b, e2) :
    R.Both({Old.Wasm.Func{x, n, _} == of : Old.Wasm.Func}, R.Both(R.ok.i32s(ls), R.ok.instrs(body)))
  (hy, (o1, o2))

def fg(+f: Sx.Wasm.Func, +of: Old.Wasm.Func) -> Type:
  R.Both({R.old.func(f) == of : Old.Wasm.Func}, R.ok.func(f))

def func.inv(f: Sx.Wasm.Func, +of: Old.Wasm.Func, h: {Dn.func(f) == Some{of} : Maybe<&2, Old.Wasm.Func>}) -> fg(f, of):
  match f:
    case Sx.Wasm.Func{+x, +ls, +body}:
      bind.inv(Nat, Old.Wasm.Func, Dn.results(ls),
        n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b => Old.Wasm.Func{x, n, b}, Dn.instrs(body)), of, h,
        fg(Sx.Wasm.Func{x, ls, body}, of),
        n => hn => hy => map.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b => Old.Wasm.Func{x, n, b}, Dn.instrs(body), of, hy,
          fg(Sx.Wasm.Func{x, ls, body}, of),
          b => hb => hy2 => func.fin(x, ls, body, n, b, of, results.inv(ls, n, hn), instrs.inv(body, b, hb), hy2)))

def fsg(+fs: List<&2, Sx.Wasm.Func>, +ys: List<&2, Old.Wasm.Func>) -> Type:
  R.Both({R.old.funcs(fs) == ys : List<&2, Old.Wasm.Func>}, R.ok.funcs(fs))

def funcs.fin(+t: Sx.Wasm.Func, +r: List<&2, Sx.Wasm.Func>, +y: Old.Wasm.Func, +ys2: List<&2, Old.Wasm.Func>, +ys: List<&2, Old.Wasm.Func>,
  it: fg(t, y), ir: fsg(r, ys2), he: {Con{y, ys2} == ys : List<&2, Old.Wasm.Func>}) -> fsg(Con{t, r}, ys):
  (e1, o1) = it
  (e2, o2) = ir
  %Equal.sym(Old.Wasm.Func, R.old.func(t), y, e1) : R.Both({Con{_, R.old.funcs(r)} == ys : List<&2, Old.Wasm.Func>}, R.ok.funcs(Con{t, r}))
  %Equal.sym(List<&2, Old.Wasm.Func>, R.old.funcs(r), ys2, e2) : R.Both({Con{y, _} == ys : List<&2, Old.Wasm.Func>}, R.ok.funcs(Con{t, r}))
  (he, (o1, o2))

def funcs.inv(fs: List<&2, Sx.Wasm.Func>, +ys: List<&2, Old.Wasm.Func>,
  h: {Dn.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Dn.func, fs) == Some{ys} : Maybe<&2, List<&2, Old.Wasm.Func>>}) -> fsg(fs, ys):
  match fs:
    case Nil{}:
      (some.inj(List<&2, Old.Wasm.Func>, Nil{}, ys, h), Unit{})
    case Con{+t, +r}:
      cons.inv(Old.Wasm.Func, Dn.func(t), Dn.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Dn.func, r), ys, h, fsg(Con{t, r}, ys),
        y => ys2 => ha => hb => he => funcs.fin(t, r, y, ys2, ys, func.inv(t, y, ha), funcs.inv(r, ys2, hb), he))

# Exports
# -------

def eg(+e: Sx.Wasm.Export, +oe: Old.Wasm.Export) -> Type:
  R.Both({H.old.export(e) == oe : Old.Wasm.Export}, H.ok.export(e))

def export.inv(e: Sx.Wasm.Export, +oe: Old.Wasm.Export, h: {Dn.export(e) == Some{oe} : Maybe<&2, Old.Wasm.Export>}) -> eg(e, oe):
  match e:
    case Sx.Wasm.Export{+n, x}:
      match x:
        case Sx.Wasm.Externidx.func{+y}:
          (some.inj(Old.Wasm.Export, Old.Wasm.Export.func{n, y}, oe, h), Unit{})
        case Sx.Wasm.Externidx.memory{+y}:
          keep.inv(Old.Wasm.Export, U32.is_zero(y), Old.Wasm.Export.memory{n}, oe, h, eg(Sx.Wasm.Export{n, Sx.Wasm.Externidx.memory{y}}, oe),
            hok => he => (he, zero.eq(y, hok)))
        case Sx.Wasm.Externidx.table{+y}:
          ns(Old.Wasm.Export, eg(Sx.Wasm.Export{n, Sx.Wasm.Externidx.table{y}}, oe), oe, h)
        case Sx.Wasm.Externidx.global{+y}:
          ns(Old.Wasm.Export, eg(Sx.Wasm.Export{n, Sx.Wasm.Externidx.global{y}}, oe), oe, h)
        case Sx.Wasm.Externidx.tag{+y}:
          ns(Old.Wasm.Export, eg(Sx.Wasm.Export{n, Sx.Wasm.Externidx.tag{y}}, oe), oe, h)

def esg(+es: List<&2, Sx.Wasm.Export>, +ys: List<&2, Old.Wasm.Export>) -> Type:
  R.Both({H.old.exports(es) == ys : List<&2, Old.Wasm.Export>}, H.ok.exports(es))

def exports.fin(+t: Sx.Wasm.Export, +r: List<&2, Sx.Wasm.Export>, +y: Old.Wasm.Export, +ys2: List<&2, Old.Wasm.Export>, +ys: List<&2, Old.Wasm.Export>,
  it: eg(t, y), ir: esg(r, ys2), he: {Con{y, ys2} == ys : List<&2, Old.Wasm.Export>}) -> esg(Con{t, r}, ys):
  (e1, o1) = it
  (e2, o2) = ir
  %Equal.sym(Old.Wasm.Export, H.old.export(t), y, e1) : R.Both({Con{_, H.old.exports(r)} == ys : List<&2, Old.Wasm.Export>}, H.ok.exports(Con{t, r}))
  %Equal.sym(List<&2, Old.Wasm.Export>, H.old.exports(r), ys2, e2) : R.Both({Con{y, _} == ys : List<&2, Old.Wasm.Export>}, H.ok.exports(Con{t, r}))
  (he, (o1, o2))

def exports.inv(es: List<&2, Sx.Wasm.Export>, +ys: List<&2, Old.Wasm.Export>,
  h: {Dn.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Dn.export, es) == Some{ys} : Maybe<&2, List<&2, Old.Wasm.Export>>}) -> esg(es, ys):
  match es:
    case Nil{}:
      (some.inj(List<&2, Old.Wasm.Export>, Nil{}, ys, h), Unit{})
    case Con{+t, +r}:
      cons.inv(Old.Wasm.Export, Dn.export(t), Dn.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Dn.export, r), ys, h, esg(Con{t, r}, ys),
        y => ys2 => ha => hb => he => exports.fin(t, r, y, ys2, ys, export.inv(t, y, ha), exports.inv(r, ys2, hb), he))

# Memory and data
# ---------------

def msg(+ms: List<&2, Sx.Wasm.Memtype>, +om: Maybe<&2, Old.Wasm.Limits>) -> Type:
  R.Both({H.old.memory(ms) == om : Maybe<&2, Old.Wasm.Limits>}, In.ok.mems(ms))

def mem.fin(w: Maybe<&2, Word(32n)>, +min: Word(64n), +om: Maybe<&2, Old.Wasm.Limits>, +ew: {Dc.Wasm.word.fit(32n, 64n, min) == w : Maybe<&2, Word(32n)>},
  h: {Dn.limits(Dc.Wasm.word.fit(32n, 64n, min)) == Some{om} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}) ->
  msg([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}], om):
  match w:
    case None{}:
      ns(Maybe<&2, Old.Wasm.Limits>, msg([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}], om), om,
        (%ew : {Dn.limits(_) == Some{om} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}
         h))
    case Some{+v}:
      +h3 : {Some{Some{Old.Wasm.Limits{U32{v}}}} == Some{om} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>} =
        (%ew : {Dn.limits(_) == Some{om} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}
         h)
      +el = fit.low(32n, 32n, min, v, ew)
      +l = Sd.Word.low(32n, 32n, min)
      (Equal.trans(Maybe<&2, Old.Wasm.Limits>, Some{Old.Wasm.Limits{U32{l}}}, Some{Old.Wasm.Limits{U32{v}}}, om,
         Equal.cong(Word(32n), Maybe<&2, Old.Wasm.Limits>, z => Some{Old.Wasm.Limits{U32{z}}}, l, v, el),
         some.inj(Maybe<&2, Old.Wasm.Limits>, Some{Old.Wasm.Limits{U32{v}}}, om, h3)),
       (%Equal.sym(Word(32n), l, v, el) : {Sd.Word.pad(32n, 32n, _) == min : Word(64n)}
        fit.pad(32n, 32n, min, v, ew)))

def memory.inv(ms: List<&2, Sx.Wasm.Memtype>, +om: Maybe<&2, Old.Wasm.Limits>,
  h: {Dn.memory(ms) == Some{om} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}) -> msg(ms, om):
  match ms:
    case Nil{}:
      (some.inj(Maybe<&2, Old.Wasm.Limits>, None{}, om, h), Unit{})
    case Con{mt, +mr}:
      match mt:
        case Sx.Wasm.Memtype{at, lims}:
          match at:
            case Sx.Wasm.Addrtype.i64{}:
              ns(Maybe<&2, Old.Wasm.Limits>, msg(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, lims}, mr}, om), om, h)
            case Sx.Wasm.Addrtype.i32{}:
              match lims:
                case Sx.Wasm.Limits{+min, max}:
                  match max:
                    case Some{+mx}:
                      ns(Maybe<&2, Old.Wasm.Limits>, msg(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}, mr}, om), om, h)
                    case None{}:
                      match mr:
                        case Con{+m2, +mr2}:
                          ns(Maybe<&2, Old.Wasm.Limits>, msg(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Con{m2, mr2}}, om), om, h)
                        case Nil{}:
                          mem.fin(Dc.Wasm.word.fit(32n, 64n, min), min, om, {==}, h)

def dsg(+ds: List<&2, Sx.Wasm.Data>, +od: Maybe<&2, Old.Wasm.Segment>) -> Type:
  R.Both({H.old.data(ds) == od : Maybe<&2, Old.Wasm.Segment>}, In.ok.datas(ds))

def data.inv(ds: List<&2, Sx.Wasm.Data>, +od: Maybe<&2, Old.Wasm.Segment>,
  h: {Dn.data(ds) == Some{od} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}) -> dsg(ds, od):
  match ds:
    case Nil{}:
      (some.inj(Maybe<&2, Old.Wasm.Segment>, None{}, od, h), Unit{})
    case Con{d, +dr}:
      match d:
        case Sx.Wasm.Data{+bs, mode}:
          match mode:
            case Sx.Wasm.Mode.passive{}:
              ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.passive{}}, dr}, od), od, h)
            case Sx.Wasm.Mode.declarative{}:
              ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.declarative{}}, dr}, od), od, h)
            case Sx.Wasm.Mode.active{+x, off}:
              match off:
                case Nil{}:
                  ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Nil{}}}, dr}, od), od, h)
                case Con{c, +offr}:
                  match c:
                    case Sx.Wasm.Instr.const{+v}:
                      match v:
                        case Sx.Wasm.Value.i32{+k}:
                          match offr:
                            case Con{+c2, +offr2}:
                              ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}, Con{c2, offr2}}}}, dr}, od), od, h)
                            case Nil{}:
                              match dr:
                                case Con{+d2, +dr2}:
                                  ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}]}}, Con{d2, dr2}}, od), od, h)
                                case Nil{}:
                                  keep.inv(Maybe<&2, Old.Wasm.Segment>, U32.is_zero(x), Some{Old.Wasm.Segment{k, bs}}, od, h,
                                    dsg([Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{k}}]}}], od),
                                    hok => he => (he, zero.eq(x, hok)))
                        case Sx.Wasm.Value.i64{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.f32{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.f64{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.v128{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.null{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.null{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.func{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.func{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.exn{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{z}}, offr}}}, dr}, od), od, h)
                        case Sx.Wasm.Value.extern{+z}:
                          ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{z}}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.unop{+t, +op}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.unop{t, op}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.binop{+t, +op}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.binop{t, op}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.eqz{+t}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.eqz{t}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.relop{+t, +op}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.relop{t, op}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.cvtop{+to, +op, +fr}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.cvtop{to, op, fr}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.vec{+op}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vec{op}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.ref_null{+ht}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_null{ht}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.ref_is_null{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_is_null{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.ref_as_non_null{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_as_non_null{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.ref_func{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_func{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.nop{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.nop{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.unreachable{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.unreachable{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.drop{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.drop{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.select{+t}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.select{t}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.local_get{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_get{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.local_set{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_set{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.local_tee{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_tee{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.global_get{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.global_get{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.global_set{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.global_set{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_get{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_get{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_set{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_set{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_size{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_size{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_grow{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_grow{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_fill{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_fill{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_copy{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_copy{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.table_init{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_init{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.elem_drop{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.elem_drop{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.load{+t, +pack, +ma}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.load{t, pack, ma}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.store{+t, +bits, +ma}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.store{t, bits, ma}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.vload{+how, +ma}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vload{how, ma}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.vload_lane{+k, +ma, +l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vload_lane{k, ma, l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.vstore{+ma}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vstore{ma}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.vstore_lane{+k, +ma, +l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vstore_lane{k, ma, l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.memory_size{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_size{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.memory_grow{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_grow{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.memory_fill{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_fill{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.memory_copy{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_copy{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.memory_init{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_init{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.data_drop{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.data_drop{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.block{+bt, +body}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.block{bt, body}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.loop{+bt, +body}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.loop{bt, body}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.if{+bt, +th, +el}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.if{bt, th, el}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.try_table{+bt, +cs, +body}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.try_table{bt, cs, body}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.br{+l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br{l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.br_if{+l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_if{l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.br_table{+ls, +d}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_table{ls, d}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.br_on_null{+l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_on_null{l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.br_on_non_null{+l}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_on_non_null{l}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.return{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return{}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.call{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.call_ref{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call_ref{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.call_indirect{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call_indirect{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.return_call{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.return_call_ref{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call_ref{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.return_call_indirect{+x, +y}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call_indirect{x, y}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.throw{+x}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.throw{x}, offr}}}, dr}, od), od, h)
                    case Sx.Wasm.Instr.throw_ref{}:
                      ns(Maybe<&2, Old.Wasm.Segment>, dsg(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.throw_ref{}, offr}}}, dr}, od), od, h)

# Modules
# -------

def mod.of.inv(
  a: Maybe<&2, List<&2, Old.Wasm.Type>>, b: Maybe<&2, List<&2, Old.Wasm.Func>>, c: Maybe<&2, Maybe<&2, Old.Wasm.Limits>>,
  d: Maybe<&2, List<&2, Old.Wasm.Export>>, e: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, +o: Old.Wasm.Module,
  h: {Dn.module.of(a, b, c, d, e) == Some{o} : Maybe<&2, Old.Wasm.Module>}, -G: Type,
  k: @+ts: List<&2, Old.Wasm.Type> -> @+fs: List<&2, Old.Wasm.Func> -> @+ms: Maybe<&2, Old.Wasm.Limits> -> @+es: List<&2, Old.Wasm.Export> ->
    @+ss: Maybe<&2, Old.Wasm.Segment> -> @ha: {a == Some{ts} : Maybe<&2, List<&2, Old.Wasm.Type>>} ->
    @hb: {b == Some{fs} : Maybe<&2, List<&2, Old.Wasm.Func>>} -> @hc: {c == Some{ms} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>} ->
    @hd: {d == Some{es} : Maybe<&2, List<&2, Old.Wasm.Export>>} -> @he: {e == Some{ss} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>} ->
    @hm: {Old.Wasm.Module{ts, fs, ms, es, ss} == o : Old.Wasm.Module} -> G
) -> G:
  match a:
    case None{}:
      ns(Old.Wasm.Module, G, o, h)
    case Some{+ts}:
      match b:
        case None{}:
          ns(Old.Wasm.Module, G, o, h)
        case Some{+fs}:
          match c:
            case None{}:
              ns(Old.Wasm.Module, G, o, h)
            case Some{+ms}:
              match d:
                case None{}:
                  ns(Old.Wasm.Module, G, o, h)
                case Some{+es}:
                  match e:
                    case None{}:
                      ns(Old.Wasm.Module, G, o, h)
                    case Some{+ss}:
                      k(ts, fs, ms, es, ss, {==}, {==}, {==}, {==}, {==}, some.inj(Old.Wasm.Module, Old.Wasm.Module{ts, fs, ms, es, ss}, o, h))

def mod.fin(
  +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +ms: List<&2, Sx.Wasm.Memtype>, +ds: List<&2, Sx.Wasm.Data>,
  +es: List<&2, Sx.Wasm.Export>, +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>, +om: Maybe<&2, Old.Wasm.Limits>,
  +oes: List<&2, Old.Wasm.Export>, +od: Maybe<&2, Old.Wasm.Segment>, +o: Old.Wasm.Module,
  it: tsg(ts, ots), ifs: fsg(fs, ofs), im: msg(ms, om), ie: esg(es, oes), id: dsg(ds, od),
  hm: {Old.Wasm.Module{ots, ofs, om, oes, od} == o : Old.Wasm.Module}
) -> R.Both({Old.Wasm.Module{R.old.types(ts), R.old.funcs(fs), H.old.memory(ms), H.old.exports(es), H.old.data(ds)} == o : Old.Wasm.Module},
    R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds)))))):
  (e1, o1) = it
  (e2, o2) = ifs
  (e3, o3) = im
  (e4, o4) = ie
  (e5, o5) = id
  %Equal.sym(List<&2, Old.Wasm.Type>, R.old.types(ts), ots, e1) :
    R.Both({Old.Wasm.Module{_, R.old.funcs(fs), H.old.memory(ms), H.old.exports(es), H.old.data(ds)} == o : Old.Wasm.Module},
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds))))))
  %Equal.sym(List<&2, Old.Wasm.Func>, R.old.funcs(fs), ofs, e2) :
    R.Both({Old.Wasm.Module{ots, _, H.old.memory(ms), H.old.exports(es), H.old.data(ds)} == o : Old.Wasm.Module},
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds))))))
  %Equal.sym(Maybe<&2, Old.Wasm.Limits>, H.old.memory(ms), om, e3) :
    R.Both({Old.Wasm.Module{ots, ofs, _, H.old.exports(es), H.old.data(ds)} == o : Old.Wasm.Module},
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds))))))
  %Equal.sym(List<&2, Old.Wasm.Export>, H.old.exports(es), oes, e4) :
    R.Both({Old.Wasm.Module{ots, ofs, om, _, H.old.data(ds)} == o : Old.Wasm.Module},
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds))))))
  %Equal.sym(Maybe<&2, Old.Wasm.Segment>, H.old.data(ds), od, e5) :
    R.Both({Old.Wasm.Module{ots, ofs, om, oes, _} == o : Old.Wasm.Module},
      R.Both(H.ok.types(ts), R.Both(R.ok.funcs(fs), R.Both(H.ok.exports(es), R.Both(In.ok.mems(ms), In.ok.datas(ds))))))
  (hm, (o1, (o2, (o4, (o3, o5)))))

def modg(+n: Sx.Wasm.Module, +o: Old.Wasm.Module) -> Type:
  R.Both({H.old.module(n) == o : Old.Wasm.Module}, In.ok.module(n))

# (B) a module that Down takes is in the subset of the run, and Down gives
# its old module
def module.inv(n: Sx.Wasm.Module, +o: Old.Wasm.Module, h: {Dn.module(n) == Some{o} : Maybe<&2, Old.Wasm.Module>}) -> modg(n, o):
  match n:
    case Sx.Wasm.Module{+ts, +fs, tb, +ms, gl, tg, el, +ds, st, +es}:
      match tb:
        case Con{+t1, +t2}:
          ns(Old.Wasm.Module, modg(Sx.Wasm.Module{ts, fs, Con{t1, t2}, ms, gl, tg, el, ds, st, es}, o), o, h)
        case Nil{}:
          match gl:
            case Con{+g1, +g2}:
              ns(Old.Wasm.Module, modg(Sx.Wasm.Module{ts, fs, Nil{}, ms, Con{g1, g2}, tg, el, ds, st, es}, o), o, h)
            case Nil{}:
              match tg:
                case Con{+g1, +g2}:
                  ns(Old.Wasm.Module, modg(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Con{g1, g2}, el, ds, st, es}, o), o, h)
                case Nil{}:
                  match el:
                    case Con{+g1, +g2}:
                      ns(Old.Wasm.Module, modg(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Con{g1, g2}, ds, st, es}, o), o, h)
                    case Nil{}:
                      match st:
                        case Some{+g1}:
                          ns(Old.Wasm.Module, modg(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, Some{g1}, es}, o), o, h)
                        case None{}:
                          mod.of.inv(Dn.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Dn.functype, ts), Dn.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Dn.func, fs),
                            Dn.memory(ms), Dn.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Dn.export, es), Dn.data(ds), o, h,
                            modg(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}, o),
                            ots => ofs => om => oes => od => ha => hb => hc => hd => he => hm =>
                              mod.fin(ts, fs, ms, ds, es, ots, ofs, om, oes, od, o, types.inv(ts, ots, ha), funcs.inv(fs, ofs, hb),
                                memory.inv(ms, om, hc), exports.inv(es, oes, hd), data.inv(ds, od, he), hm))
