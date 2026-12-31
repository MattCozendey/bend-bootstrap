# Wasm proofs: structural views and eliminators for Wasm AST types
# ================================================================

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/view_pick.bend as Vp
import ../../../../Shared/proofs/nums.bend as Nu

# Function dispatch on Sx.Wasm.Value (9 constructors)
# ---------------------------------------------------

def Val.sees(-R: Type, -view: Sx.Wasm.Value -> R) -> Sx.Wasm.Value -> R -> Type:
  Vp.cases(Sx.Wasm.Value -> R -> Type,
    \{Sx.Wasm.Value.i32: w => Vp.Mark(R, view(Sx.Wasm.Value.i32{w}));
    \{Sx.Wasm.Value.i64: w => Vp.Mark(R, view(Sx.Wasm.Value.i64{w}));
    \{Sx.Wasm.Value.f32: w => Vp.Mark(R, view(Sx.Wasm.Value.f32{w}));
    \{Sx.Wasm.Value.f64: w => Vp.Mark(R, view(Sx.Wasm.Value.f64{w}));
    \{Sx.Wasm.Value.v128: w => Vp.Mark(R, view(Sx.Wasm.Value.v128{w}));
    \{Sx.Wasm.Value.null: w => Vp.Mark(R, view(Sx.Wasm.Value.null{w}));
    \{Sx.Wasm.Value.func: w => Vp.Mark(R, view(Sx.Wasm.Value.func{w}));
    \{Sx.Wasm.Value.exn: w => Vp.Mark(R, view(Sx.Wasm.Value.exn{w}));
    \{Sx.Wasm.Value.extern: w => Vp.Mark(R, view(Sx.Wasm.Value.extern{w})); \{}}}}}}}}}})

def Val.def(-R: Type, d: Sx.Wasm.Value -> R) -> Sx.Wasm.Value -> R:
  \{Sx.Wasm.Value.i32: +w => d(Sx.Wasm.Value.i32{w});
  \{Sx.Wasm.Value.i64: +w => d(Sx.Wasm.Value.i64{w});
  \{Sx.Wasm.Value.f32: +w => d(Sx.Wasm.Value.f32{w});
  \{Sx.Wasm.Value.f64: +w => d(Sx.Wasm.Value.f64{w});
  \{Sx.Wasm.Value.v128: +w => d(Sx.Wasm.Value.v128{w});
  \{Sx.Wasm.Value.null: +w => d(Sx.Wasm.Value.null{w});
  \{Sx.Wasm.Value.func: +w => d(Sx.Wasm.Value.func{w});
  \{Sx.Wasm.Value.exn: +w => d(Sx.Wasm.Value.exn{w});
  \{Sx.Wasm.Value.extern: +w => d(Sx.Wasm.Value.extern{w}); \{}}}}}}}}}}

def Val.rw(+v: Sx.Wasm.Value, -R: Type, -f: Sx.Wasm.Value -> R, -d: Sx.Wasm.Value -> R, -G: Sx.Wasm.Value -> R -> Type,
  hd: @+w: Sx.Wasm.Value -> G(w, d(w)), e: {f(v) == d(v) : R}) -> G(v, f(v)):
  %Equal.sym(R, f(v), d(v), e) : G(v, _)
  hd(v)

def Val.i32.mask(-R: Type, f: Sx.Wasm.Value -> R, d: Sx.Wasm.Value -> R) -> Sx.Wasm.Value -> R:
  \{Sx.Wasm.Value.i32: +w => d(Sx.Wasm.Value.i32{w});
  \{Sx.Wasm.Value.i64: +w => f(Sx.Wasm.Value.i64{w});
  \{Sx.Wasm.Value.f32: +w => f(Sx.Wasm.Value.f32{w});
  \{Sx.Wasm.Value.f64: +w => f(Sx.Wasm.Value.f64{w});
  \{Sx.Wasm.Value.v128: +w => f(Sx.Wasm.Value.v128{w});
  \{Sx.Wasm.Value.null: +w => f(Sx.Wasm.Value.null{w});
  \{Sx.Wasm.Value.func: +w => f(Sx.Wasm.Value.func{w});
  \{Sx.Wasm.Value.exn: +w => f(Sx.Wasm.Value.exn{w});
  \{Sx.Wasm.Value.extern: +w => f(Sx.Wasm.Value.extern{w}); \{}}}}}}}}}}

def Val.I32(-R: Type, -f: Sx.Wasm.Value -> R, -d: Sx.Wasm.Value -> R) -> Type:
  {Val.sees(R, Val.i32.mask(R, f, d)) == Val.sees(R, Val.def(R, d)) : Sx.Wasm.Value -> R -> Type}

def Val.i32(v: Sx.Wasm.Value, -R: Type, -f: Sx.Wasm.Value -> R, -d: Sx.Wasm.Value -> R, -G: Sx.Wasm.Value -> R -> Type,
  hd: @+w: Sx.Wasm.Value -> G(w, d(w)),
  e: Val.I32(R, f, d),
  hi: @+w: U32 -> G(Sx.Wasm.Value.i32{w}, f(Sx.Wasm.Value.i32{w}))) -> G(v, f(v)):
  match v:
    case Sx.Wasm.Value.i32{+w}: hi(w)
    case Sx.Wasm.Value.i64{+w}: Val.rw(Sx.Wasm.Value.i64{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.i64{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.i64{w}), {==}))
    case Sx.Wasm.Value.f32{+w}: Val.rw(Sx.Wasm.Value.f32{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.f32{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.f32{w}), {==}))
    case Sx.Wasm.Value.f64{+w}: Val.rw(Sx.Wasm.Value.f64{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.f64{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.f64{w}), {==}))
    case Sx.Wasm.Value.v128{+w}: Val.rw(Sx.Wasm.Value.v128{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.v128{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.v128{w}), {==}))
    case Sx.Wasm.Value.null{+w}: Val.rw(Sx.Wasm.Value.null{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.null{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.null{w}), {==}))
    case Sx.Wasm.Value.func{+w}: Val.rw(Sx.Wasm.Value.func{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.func{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.func{w}), {==}))
    case Sx.Wasm.Value.exn{+w}: Val.rw(Sx.Wasm.Value.exn{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.exn{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.exn{w}), {==}))
    case Sx.Wasm.Value.extern{+w}: Val.rw(Sx.Wasm.Value.extern{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.extern{w}, Val.sees(R, Val.i32.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.extern{w}), {==}))

def Val.num.mask(-R: Type, f: Sx.Wasm.Value -> R, d: Sx.Wasm.Value -> R) -> Sx.Wasm.Value -> R:
  \{Sx.Wasm.Value.i32: +w => d(Sx.Wasm.Value.i32{w});
  \{Sx.Wasm.Value.i64: +w => d(Sx.Wasm.Value.i64{w});
  \{Sx.Wasm.Value.f32: +w => d(Sx.Wasm.Value.f32{w});
  \{Sx.Wasm.Value.f64: +w => d(Sx.Wasm.Value.f64{w});
  \{Sx.Wasm.Value.v128: +w => f(Sx.Wasm.Value.v128{w});
  \{Sx.Wasm.Value.null: +w => f(Sx.Wasm.Value.null{w});
  \{Sx.Wasm.Value.func: +w => f(Sx.Wasm.Value.func{w});
  \{Sx.Wasm.Value.exn: +w => f(Sx.Wasm.Value.exn{w});
  \{Sx.Wasm.Value.extern: +w => f(Sx.Wasm.Value.extern{w}); \{}}}}}}}}}}

def Val.num(v: Sx.Wasm.Value, -R: Type, -f: Sx.Wasm.Value -> R, -d: Sx.Wasm.Value -> R, -G: Sx.Wasm.Value -> R -> Type,
  hd: @+w: Sx.Wasm.Value -> G(w, d(w)),
  e: {Val.sees(R, Val.num.mask(R, f, d)) == Val.sees(R, Val.def(R, d)) : Sx.Wasm.Value -> R -> Type},
  h32: @+w: U32 -> G(Sx.Wasm.Value.i32{w}, f(Sx.Wasm.Value.i32{w})),
  h64: @+w: Word(Nu.n64()) -> G(Sx.Wasm.Value.i64{w}, f(Sx.Wasm.Value.i64{w})),
  hf32: @+w: Word(Nu.n32()) -> G(Sx.Wasm.Value.f32{w}, f(Sx.Wasm.Value.f32{w})),
  hf64: @+w: Word(Nu.n64()) -> G(Sx.Wasm.Value.f64{w}, f(Sx.Wasm.Value.f64{w}))) -> G(v, f(v)):
  match v:
    case Sx.Wasm.Value.i32{+w}: h32(w)
    case Sx.Wasm.Value.i64{+w}: h64(w)
    case Sx.Wasm.Value.f32{+w}: hf32(w)
    case Sx.Wasm.Value.f64{+w}: hf64(w)
    case Sx.Wasm.Value.v128{+w}: Val.rw(Sx.Wasm.Value.v128{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.v128{w}, Val.sees(R, Val.num.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.v128{w}), {==}))
    case Sx.Wasm.Value.null{+w}: Val.rw(Sx.Wasm.Value.null{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.null{w}, Val.sees(R, Val.num.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.null{w}), {==}))
    case Sx.Wasm.Value.func{+w}: Val.rw(Sx.Wasm.Value.func{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.func{w}, Val.sees(R, Val.num.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.func{w}), {==}))
    case Sx.Wasm.Value.exn{+w}: Val.rw(Sx.Wasm.Value.exn{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.exn{w}, Val.sees(R, Val.num.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.exn{w}), {==}))
    case Sx.Wasm.Value.extern{+w}: Val.rw(Sx.Wasm.Value.extern{w}, R, f, d, G, hd, Vp.point(Sx.Wasm.Value, R, Sx.Wasm.Value.extern{w}, Val.sees(R, Val.num.mask(R, f, d)), Val.sees(R, Val.def(R, d)), e, d(Sx.Wasm.Value.extern{w}), {==}))

# Bool dispatch on Sx.Wasm.Value (0:i32 1:i64 2:f32)
# --------------------------------------------------

def Val.false() -> Sx.Wasm.Value -> Bool:
  Val.def(Bool, _ => False{})

def Val.mask_b(+idx: Nat, pr: Sx.Wasm.Value -> Bool) -> Sx.Wasm.Value -> Bool:
  \{Sx.Wasm.Value.i32: +w => Vp.mask.b(Nat.is_eq(idx, 0n), pr(Sx.Wasm.Value.i32{w}));
  \{Sx.Wasm.Value.i64: +w => Vp.mask.b(Nat.is_eq(idx, 1n), pr(Sx.Wasm.Value.i64{w}));
  \{Sx.Wasm.Value.f32: +w => Vp.mask.b(Nat.is_eq(idx, 2n), pr(Sx.Wasm.Value.f32{w}));
  \{Sx.Wasm.Value.f64: +w => pr(Sx.Wasm.Value.f64{w});
  \{Sx.Wasm.Value.v128: +w => pr(Sx.Wasm.Value.v128{w});
  \{Sx.Wasm.Value.null: +w => pr(Sx.Wasm.Value.null{w});
  \{Sx.Wasm.Value.func: +w => pr(Sx.Wasm.Value.func{w});
  \{Sx.Wasm.Value.exn: +w => pr(Sx.Wasm.Value.exn{w});
  \{Sx.Wasm.Value.extern: +w => pr(Sx.Wasm.Value.extern{w}); \{}}}}}}}}}}

def Val.HitB(idx: Nat, pr: Sx.Wasm.Value -> Bool, G: Sx.Wasm.Value -> Type) -> Type:
  match idx:
    case 0n: @+w: U32 -> {pr(Sx.Wasm.Value.i32{w}) == True{} : Bool} -> G(Sx.Wasm.Value.i32{w})
    case 1n: @+w: Word(Nu.n64()) -> {pr(Sx.Wasm.Value.i64{w}) == True{} : Bool} -> G(Sx.Wasm.Value.i64{w})
    case 2n: @+w: Word(Nu.n32()) -> {pr(Sx.Wasm.Value.f32{w}) == True{} : Bool} -> G(Sx.Wasm.Value.f32{w})
    case _: Unit

def rw.b(-a: Bool, -b: Bool, -G: Type, h: {a == True{} : Bool}, e: {a == b : Bool}, hq: {b == True{} : Bool} -> G) -> G:
  hq((%e : {_ == True{} : Bool}; h))

def Val.at.b(+idx: Nat, v: Sx.Wasm.Value, -pr: Sx.Wasm.Value -> Bool, -G: Sx.Wasm.Value -> Type,
  h: {pr(v) == True{} : Bool},
  e: {Val.sees(Bool, Val.mask_b(idx, pr)) == Val.sees(Bool, Val.false()) : Sx.Wasm.Value -> Bool -> Type},
  hit: Val.HitB(idx, pr, G)) -> G(v):
  match v:
    case Sx.Wasm.Value.i32{+w}: Vp.at.b(idx, 0n, pr(Sx.Wasm.Value.i32{w}), G(Sx.Wasm.Value.i32{w}), n => Val.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.i32{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), hit, f => t => f(w, t))
    case Sx.Wasm.Value.i64{+w}: Vp.at.b(idx, 1n, pr(Sx.Wasm.Value.i64{w}), G(Sx.Wasm.Value.i64{w}), n => Val.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.i64{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), hit, f => t => f(w, t))
    case Sx.Wasm.Value.f32{+w}: Vp.at.b(idx, 2n, pr(Sx.Wasm.Value.f32{w}), G(Sx.Wasm.Value.f32{w}), n => Val.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.f32{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), hit, f => t => f(w, t))
    case Sx.Wasm.Value.f64{+w}: rw.b(pr(Sx.Wasm.Value.f64{w}), False{}, G(Sx.Wasm.Value.f64{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.f64{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.f64{w}), f))
    case Sx.Wasm.Value.v128{+w}: rw.b(pr(Sx.Wasm.Value.v128{w}), False{}, G(Sx.Wasm.Value.v128{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.v128{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.v128{w}), f))
    case Sx.Wasm.Value.null{+w}: rw.b(pr(Sx.Wasm.Value.null{w}), False{}, G(Sx.Wasm.Value.null{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.null{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.null{w}), f))
    case Sx.Wasm.Value.func{+w}: rw.b(pr(Sx.Wasm.Value.func{w}), False{}, G(Sx.Wasm.Value.func{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.func{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.func{w}), f))
    case Sx.Wasm.Value.exn{+w}: rw.b(pr(Sx.Wasm.Value.exn{w}), False{}, G(Sx.Wasm.Value.exn{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.exn{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.exn{w}), f))
    case Sx.Wasm.Value.extern{+w}: rw.b(pr(Sx.Wasm.Value.extern{w}), False{}, G(Sx.Wasm.Value.extern{w}), h, Vp.point(Sx.Wasm.Value, Bool, Sx.Wasm.Value.extern{w}, Val.sees(Bool, Val.mask_b(idx, pr)), Val.sees(Bool, Val.false()), e, False{}, {==}), f => K.ff(G(Sx.Wasm.Value.extern{w}), f))

def Val.all_false(v: Sx.Wasm.Value, -pr: Sx.Wasm.Value -> Bool, -G: Sx.Wasm.Value -> Type,
  h: {pr(v) == True{} : Bool}, e: {Val.sees(Bool, Val.mask_b(9n, pr)) == Val.sees(Bool, Val.false()) : Sx.Wasm.Value -> Bool -> Type}) -> G(v):
  Val.at.b(9n, v, pr, G, h, e, Unit{})

# Bool dispatch on Sx.Wasm.Instr (0:const 1:unop 2:binop 4:relop 5:cvtop 14:select 15:local_get 17:local_tee)
# ----------------------------------------------------------------------------------------------------------

def at.b_to.go(+idx: Nat, +k: Nat, b: Bool, eb: {Nat.is_eq(idx, k) == b : Bool},
  -pr_x: Bool, -q_x: Bool, -G: Type, -Hit: Nat -> Type,
  h: {pr_x == True{} : Bool},
  ec: {Vp.mask.b(Nat.is_eq(idx, k), pr_x) == q_x : Bool},
  hq: {q_x == True{} : Bool} -> G,
  hit: Hit(idx),
  use: Hit(k) -> {pr_x == True{} : Bool} -> G) -> G:
  match b:
    case True{}: use((%K.eq.nat(idx, k, eb) : Hit(_); hit), h)
    case False{}:
      e1 = {(%eb : {Vp.mask.b(_, pr_x) == q_x : Bool}; ec) : {pr_x == q_x : Bool}}
      hq((%e1 : {_ == True{} : Bool}; h))

def at.b_to(+idx: Nat, +k: Nat, -pr_x: Bool, -q_x: Bool, -G: Type, -Hit: Nat -> Type,
  h: {pr_x == True{} : Bool},
  ec: {Vp.mask.b(Nat.is_eq(idx, k), pr_x) == q_x : Bool},
  hq: {q_x == True{} : Bool} -> G,
  hit: Hit(idx),
  use: Hit(k) -> {pr_x == True{} : Bool} -> G) -> G:
  at.b_to.go(idx, k, Nat.is_eq(idx, k), {==}, pr_x, q_x, G, Hit, h, ec, hq, hit, use)

def Instr.sees(-view: Sx.Wasm.Instr -> Bool) -> Sx.Wasm.Instr -> Bool -> Type:
  Vp.cases(Sx.Wasm.Instr -> Bool -> Type,
    \{Sx.Wasm.Instr.const: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.const{a})); \{Sx.Wasm.Instr.unop: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.unop{a, b})); \{Sx.Wasm.Instr.binop: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.binop{a, b}));
    \{Sx.Wasm.Instr.eqz: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.eqz{a})); \{Sx.Wasm.Instr.relop: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.relop{a, b})); \{Sx.Wasm.Instr.cvtop: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.cvtop{a, b, c}));
    \{Sx.Wasm.Instr.vec: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.vec{a})); \{Sx.Wasm.Instr.ref_null: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.ref_null{a})); \{Sx.Wasm.Instr.ref_is_null: Vp.Mark(Bool, view(Sx.Wasm.Instr.ref_is_null{}));
    \{Sx.Wasm.Instr.ref_as_non_null: Vp.Mark(Bool, view(Sx.Wasm.Instr.ref_as_non_null{})); \{Sx.Wasm.Instr.ref_func: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.ref_func{a})); \{Sx.Wasm.Instr.nop: Vp.Mark(Bool, view(Sx.Wasm.Instr.nop{}));
    \{Sx.Wasm.Instr.unreachable: Vp.Mark(Bool, view(Sx.Wasm.Instr.unreachable{})); \{Sx.Wasm.Instr.drop: Vp.Mark(Bool, view(Sx.Wasm.Instr.drop{})); \{Sx.Wasm.Instr.select: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.select{a}));
    \{Sx.Wasm.Instr.local_get: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.local_get{a})); \{Sx.Wasm.Instr.local_set: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.local_set{a})); \{Sx.Wasm.Instr.local_tee: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.local_tee{a}));
    \{Sx.Wasm.Instr.global_get: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.global_get{a})); \{Sx.Wasm.Instr.global_set: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.global_set{a})); \{Sx.Wasm.Instr.table_get: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_get{a}));
    \{Sx.Wasm.Instr.table_set: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_set{a})); \{Sx.Wasm.Instr.table_size: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_size{a})); \{Sx.Wasm.Instr.table_grow: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_grow{a}));
    \{Sx.Wasm.Instr.table_fill: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_fill{a})); \{Sx.Wasm.Instr.table_copy: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_copy{a, b})); \{Sx.Wasm.Instr.table_init: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.table_init{a, b}));
    \{Sx.Wasm.Instr.elem_drop: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.elem_drop{a})); \{Sx.Wasm.Instr.load: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.load{a, b, c})); \{Sx.Wasm.Instr.store: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.store{a, b, c}));
    \{Sx.Wasm.Instr.vload: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.vload{a, b})); \{Sx.Wasm.Instr.vload_lane: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.vload_lane{a, b, c})); \{Sx.Wasm.Instr.vstore: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.vstore{a}));
    \{Sx.Wasm.Instr.vstore_lane: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.vstore_lane{a, b, c})); \{Sx.Wasm.Instr.memory_size: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.memory_size{a})); \{Sx.Wasm.Instr.memory_grow: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.memory_grow{a}));
    \{Sx.Wasm.Instr.memory_fill: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.memory_fill{a})); \{Sx.Wasm.Instr.memory_copy: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.memory_copy{a, b})); \{Sx.Wasm.Instr.memory_init: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.memory_init{a, b}));
    \{Sx.Wasm.Instr.data_drop: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.data_drop{a})); \{Sx.Wasm.Instr.block: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.block{a, b})); \{Sx.Wasm.Instr.loop: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.loop{a, b}));
    \{Sx.Wasm.Instr.if: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.if{a, b, c})); \{Sx.Wasm.Instr.try_table: a => b => c => Vp.Mark(Bool, view(Sx.Wasm.Instr.try_table{a, b, c})); \{Sx.Wasm.Instr.br: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.br{a}));
    \{Sx.Wasm.Instr.br_if: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.br_if{a})); \{Sx.Wasm.Instr.br_table: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.br_table{a, b})); \{Sx.Wasm.Instr.br_on_null: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.br_on_null{a}));
    \{Sx.Wasm.Instr.br_on_non_null: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.br_on_non_null{a})); \{Sx.Wasm.Instr.return: Vp.Mark(Bool, view(Sx.Wasm.Instr.return{})); \{Sx.Wasm.Instr.call: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.call{a}));
    \{Sx.Wasm.Instr.call_ref: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.call_ref{a})); \{Sx.Wasm.Instr.call_indirect: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.call_indirect{a, b})); \{Sx.Wasm.Instr.return_call: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.return_call{a}));
    \{Sx.Wasm.Instr.return_call_ref: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.return_call_ref{a})); \{Sx.Wasm.Instr.return_call_indirect: a => b => Vp.Mark(Bool, view(Sx.Wasm.Instr.return_call_indirect{a, b}));
    \{Sx.Wasm.Instr.throw: a => Vp.Mark(Bool, view(Sx.Wasm.Instr.throw{a})); \{Sx.Wasm.Instr.throw_ref: Vp.Mark(Bool, view(Sx.Wasm.Instr.throw_ref{})); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})

def Instr.def_b(q: Sx.Wasm.Instr -> Bool) -> Sx.Wasm.Instr -> Bool:
  \{Sx.Wasm.Instr.const: a => q(Sx.Wasm.Instr.const{a}); \{Sx.Wasm.Instr.unop: a => b => q(Sx.Wasm.Instr.unop{a, b}); \{Sx.Wasm.Instr.binop: a => b => q(Sx.Wasm.Instr.binop{a, b});
  \{Sx.Wasm.Instr.eqz: a => q(Sx.Wasm.Instr.eqz{a}); \{Sx.Wasm.Instr.relop: a => b => q(Sx.Wasm.Instr.relop{a, b}); \{Sx.Wasm.Instr.cvtop: a => b => c => q(Sx.Wasm.Instr.cvtop{a, b, c});
  \{Sx.Wasm.Instr.vec: a => q(Sx.Wasm.Instr.vec{a}); \{Sx.Wasm.Instr.ref_null: a => q(Sx.Wasm.Instr.ref_null{a}); \{Sx.Wasm.Instr.ref_is_null: q(Sx.Wasm.Instr.ref_is_null{});
  \{Sx.Wasm.Instr.ref_as_non_null: q(Sx.Wasm.Instr.ref_as_non_null{}); \{Sx.Wasm.Instr.ref_func: a => q(Sx.Wasm.Instr.ref_func{a}); \{Sx.Wasm.Instr.nop: q(Sx.Wasm.Instr.nop{});
  \{Sx.Wasm.Instr.unreachable: q(Sx.Wasm.Instr.unreachable{}); \{Sx.Wasm.Instr.drop: q(Sx.Wasm.Instr.drop{}); \{Sx.Wasm.Instr.select: a => q(Sx.Wasm.Instr.select{a});
  \{Sx.Wasm.Instr.local_get: a => q(Sx.Wasm.Instr.local_get{a}); \{Sx.Wasm.Instr.local_set: a => q(Sx.Wasm.Instr.local_set{a}); \{Sx.Wasm.Instr.local_tee: a => q(Sx.Wasm.Instr.local_tee{a});
  \{Sx.Wasm.Instr.global_get: a => q(Sx.Wasm.Instr.global_get{a}); \{Sx.Wasm.Instr.global_set: a => q(Sx.Wasm.Instr.global_set{a}); \{Sx.Wasm.Instr.table_get: a => q(Sx.Wasm.Instr.table_get{a});
  \{Sx.Wasm.Instr.table_set: a => q(Sx.Wasm.Instr.table_set{a}); \{Sx.Wasm.Instr.table_size: a => q(Sx.Wasm.Instr.table_size{a}); \{Sx.Wasm.Instr.table_grow: a => q(Sx.Wasm.Instr.table_grow{a});
  \{Sx.Wasm.Instr.table_fill: a => q(Sx.Wasm.Instr.table_fill{a}); \{Sx.Wasm.Instr.table_copy: a => b => q(Sx.Wasm.Instr.table_copy{a, b}); \{Sx.Wasm.Instr.table_init: a => b => q(Sx.Wasm.Instr.table_init{a, b});
  \{Sx.Wasm.Instr.elem_drop: a => q(Sx.Wasm.Instr.elem_drop{a}); \{Sx.Wasm.Instr.load: a => b => c => q(Sx.Wasm.Instr.load{a, b, c}); \{Sx.Wasm.Instr.store: a => b => c => q(Sx.Wasm.Instr.store{a, b, c});
  \{Sx.Wasm.Instr.vload: a => b => q(Sx.Wasm.Instr.vload{a, b}); \{Sx.Wasm.Instr.vload_lane: a => b => c => q(Sx.Wasm.Instr.vload_lane{a, b, c}); \{Sx.Wasm.Instr.vstore: a => q(Sx.Wasm.Instr.vstore{a});
  \{Sx.Wasm.Instr.vstore_lane: a => b => c => q(Sx.Wasm.Instr.vstore_lane{a, b, c}); \{Sx.Wasm.Instr.memory_size: a => q(Sx.Wasm.Instr.memory_size{a}); \{Sx.Wasm.Instr.memory_grow: a => q(Sx.Wasm.Instr.memory_grow{a});
  \{Sx.Wasm.Instr.memory_fill: a => q(Sx.Wasm.Instr.memory_fill{a}); \{Sx.Wasm.Instr.memory_copy: a => b => q(Sx.Wasm.Instr.memory_copy{a, b}); \{Sx.Wasm.Instr.memory_init: a => b => q(Sx.Wasm.Instr.memory_init{a, b});
  \{Sx.Wasm.Instr.data_drop: a => q(Sx.Wasm.Instr.data_drop{a}); \{Sx.Wasm.Instr.block: a => b => q(Sx.Wasm.Instr.block{a, b}); \{Sx.Wasm.Instr.loop: a => b => q(Sx.Wasm.Instr.loop{a, b});
  \{Sx.Wasm.Instr.if: a => b => c => q(Sx.Wasm.Instr.if{a, b, c}); \{Sx.Wasm.Instr.try_table: a => b => c => q(Sx.Wasm.Instr.try_table{a, b, c}); \{Sx.Wasm.Instr.br: a => q(Sx.Wasm.Instr.br{a});
  \{Sx.Wasm.Instr.br_if: a => q(Sx.Wasm.Instr.br_if{a}); \{Sx.Wasm.Instr.br_table: a => b => q(Sx.Wasm.Instr.br_table{a, b}); \{Sx.Wasm.Instr.br_on_null: a => q(Sx.Wasm.Instr.br_on_null{a});
  \{Sx.Wasm.Instr.br_on_non_null: a => q(Sx.Wasm.Instr.br_on_non_null{a}); \{Sx.Wasm.Instr.return: q(Sx.Wasm.Instr.return{}); \{Sx.Wasm.Instr.call: a => q(Sx.Wasm.Instr.call{a});
  \{Sx.Wasm.Instr.call_ref: a => q(Sx.Wasm.Instr.call_ref{a}); \{Sx.Wasm.Instr.call_indirect: a => b => q(Sx.Wasm.Instr.call_indirect{a, b}); \{Sx.Wasm.Instr.return_call: a => q(Sx.Wasm.Instr.return_call{a});
  \{Sx.Wasm.Instr.return_call_ref: a => q(Sx.Wasm.Instr.return_call_ref{a}); \{Sx.Wasm.Instr.return_call_indirect: a => b => q(Sx.Wasm.Instr.return_call_indirect{a, b});
  \{Sx.Wasm.Instr.throw: a => q(Sx.Wasm.Instr.throw{a}); \{Sx.Wasm.Instr.throw_ref: q(Sx.Wasm.Instr.throw_ref{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Instr.false() -> Sx.Wasm.Instr -> Bool:
  Instr.def_b(_ => False{})

def Instr.mask_b(+idx: Nat, pr: Sx.Wasm.Instr -> Bool) -> Sx.Wasm.Instr -> Bool:
  \{Sx.Wasm.Instr.const: +a => Vp.mask.b(Nat.is_eq(idx, 0n), pr(Sx.Wasm.Instr.const{a}));
  \{Sx.Wasm.Instr.unop: +a => +b => Vp.mask.b(Nat.is_eq(idx, 1n), pr(Sx.Wasm.Instr.unop{a, b}));
  \{Sx.Wasm.Instr.binop: +a => +b => Vp.mask.b(Nat.is_eq(idx, 2n), pr(Sx.Wasm.Instr.binop{a, b}));
  \{Sx.Wasm.Instr.eqz: +a => pr(Sx.Wasm.Instr.eqz{a});
  \{Sx.Wasm.Instr.relop: +a => +b => Vp.mask.b(Nat.is_eq(idx, 4n), pr(Sx.Wasm.Instr.relop{a, b}));
  \{Sx.Wasm.Instr.cvtop: +a => +b => +c => Vp.mask.b(Nat.is_eq(idx, 5n), pr(Sx.Wasm.Instr.cvtop{a, b, c}));
  \{Sx.Wasm.Instr.vec: +a => pr(Sx.Wasm.Instr.vec{a}); \{Sx.Wasm.Instr.ref_null: +a => pr(Sx.Wasm.Instr.ref_null{a});
  \{Sx.Wasm.Instr.ref_is_null: pr(Sx.Wasm.Instr.ref_is_null{}); \{Sx.Wasm.Instr.ref_as_non_null: pr(Sx.Wasm.Instr.ref_as_non_null{});
  \{Sx.Wasm.Instr.ref_func: +a => pr(Sx.Wasm.Instr.ref_func{a}); \{Sx.Wasm.Instr.nop: pr(Sx.Wasm.Instr.nop{});
  \{Sx.Wasm.Instr.unreachable: pr(Sx.Wasm.Instr.unreachable{}); \{Sx.Wasm.Instr.drop: pr(Sx.Wasm.Instr.drop{});
  \{Sx.Wasm.Instr.select: +a => Vp.mask.b(Nat.is_eq(idx, 14n), pr(Sx.Wasm.Instr.select{a}));
  \{Sx.Wasm.Instr.local_get: +a => Vp.mask.b(Nat.is_eq(idx, 15n), pr(Sx.Wasm.Instr.local_get{a}));
  \{Sx.Wasm.Instr.local_set: +a => pr(Sx.Wasm.Instr.local_set{a});
  \{Sx.Wasm.Instr.local_tee: +a => Vp.mask.b(Nat.is_eq(idx, Nu.n17()), pr(Sx.Wasm.Instr.local_tee{a}));
  \{Sx.Wasm.Instr.global_get: +a => pr(Sx.Wasm.Instr.global_get{a}); \{Sx.Wasm.Instr.global_set: +a => pr(Sx.Wasm.Instr.global_set{a});
  \{Sx.Wasm.Instr.table_get: +a => pr(Sx.Wasm.Instr.table_get{a}); \{Sx.Wasm.Instr.table_set: +a => pr(Sx.Wasm.Instr.table_set{a});
  \{Sx.Wasm.Instr.table_size: +a => pr(Sx.Wasm.Instr.table_size{a}); \{Sx.Wasm.Instr.table_grow: +a => pr(Sx.Wasm.Instr.table_grow{a});
  \{Sx.Wasm.Instr.table_fill: +a => pr(Sx.Wasm.Instr.table_fill{a}); \{Sx.Wasm.Instr.table_copy: +a => +b => pr(Sx.Wasm.Instr.table_copy{a, b});
  \{Sx.Wasm.Instr.table_init: +a => +b => pr(Sx.Wasm.Instr.table_init{a, b}); \{Sx.Wasm.Instr.elem_drop: +a => pr(Sx.Wasm.Instr.elem_drop{a});
  \{Sx.Wasm.Instr.load: +a => +b => +c => pr(Sx.Wasm.Instr.load{a, b, c}); \{Sx.Wasm.Instr.store: +a => +b => +c => pr(Sx.Wasm.Instr.store{a, b, c});
  \{Sx.Wasm.Instr.vload: +a => +b => pr(Sx.Wasm.Instr.vload{a, b}); \{Sx.Wasm.Instr.vload_lane: +a => +b => +c => pr(Sx.Wasm.Instr.vload_lane{a, b, c});
  \{Sx.Wasm.Instr.vstore: +a => pr(Sx.Wasm.Instr.vstore{a}); \{Sx.Wasm.Instr.vstore_lane: +a => +b => +c => pr(Sx.Wasm.Instr.vstore_lane{a, b, c});
  \{Sx.Wasm.Instr.memory_size: +a => pr(Sx.Wasm.Instr.memory_size{a}); \{Sx.Wasm.Instr.memory_grow: +a => pr(Sx.Wasm.Instr.memory_grow{a});
  \{Sx.Wasm.Instr.memory_fill: +a => pr(Sx.Wasm.Instr.memory_fill{a}); \{Sx.Wasm.Instr.memory_copy: +a => +b => pr(Sx.Wasm.Instr.memory_copy{a, b});
  \{Sx.Wasm.Instr.memory_init: +a => +b => pr(Sx.Wasm.Instr.memory_init{a, b}); \{Sx.Wasm.Instr.data_drop: +a => pr(Sx.Wasm.Instr.data_drop{a});
  \{Sx.Wasm.Instr.block: +a => +b => pr(Sx.Wasm.Instr.block{a, b}); \{Sx.Wasm.Instr.loop: +a => +b => pr(Sx.Wasm.Instr.loop{a, b});
  \{Sx.Wasm.Instr.if: +a => +b => +c => pr(Sx.Wasm.Instr.if{a, b, c}); \{Sx.Wasm.Instr.try_table: +a => +b => +c => pr(Sx.Wasm.Instr.try_table{a, b, c});
  \{Sx.Wasm.Instr.br: +a => pr(Sx.Wasm.Instr.br{a}); \{Sx.Wasm.Instr.br_if: +a => pr(Sx.Wasm.Instr.br_if{a});
  \{Sx.Wasm.Instr.br_table: +a => +b => pr(Sx.Wasm.Instr.br_table{a, b}); \{Sx.Wasm.Instr.br_on_null: +a => pr(Sx.Wasm.Instr.br_on_null{a});
  \{Sx.Wasm.Instr.br_on_non_null: +a => pr(Sx.Wasm.Instr.br_on_non_null{a}); \{Sx.Wasm.Instr.return: pr(Sx.Wasm.Instr.return{});
  \{Sx.Wasm.Instr.call: +a => pr(Sx.Wasm.Instr.call{a}); \{Sx.Wasm.Instr.call_ref: +a => pr(Sx.Wasm.Instr.call_ref{a});
  \{Sx.Wasm.Instr.call_indirect: +a => +b => pr(Sx.Wasm.Instr.call_indirect{a, b}); \{Sx.Wasm.Instr.return_call: +a => pr(Sx.Wasm.Instr.return_call{a});
  \{Sx.Wasm.Instr.return_call_ref: +a => pr(Sx.Wasm.Instr.return_call_ref{a}); \{Sx.Wasm.Instr.return_call_indirect: +a => +b => pr(Sx.Wasm.Instr.return_call_indirect{a, b});
  \{Sx.Wasm.Instr.throw: +a => pr(Sx.Wasm.Instr.throw{a}); \{Sx.Wasm.Instr.throw_ref: pr(Sx.Wasm.Instr.throw_ref{}); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def Instr.HitB(idx: Nat, pr: Sx.Wasm.Instr -> Bool, G: Sx.Wasm.Instr -> Type) -> Type:
  match idx:
    case 0n: @+v: Sx.Wasm.Value -> {pr(Sx.Wasm.Instr.const{v}) == True{} : Bool} -> G(Sx.Wasm.Instr.const{v})
    case 1n: @+t: Sx.Wasm.Numtype -> @+o: Sx.Wasm.Unop -> {pr(Sx.Wasm.Instr.unop{t, o}) == True{} : Bool} -> G(Sx.Wasm.Instr.unop{t, o})
    case 2n: @+t: Sx.Wasm.Numtype -> @+o: Sx.Wasm.Binop -> {pr(Sx.Wasm.Instr.binop{t, o}) == True{} : Bool} -> G(Sx.Wasm.Instr.binop{t, o})
    case 4n: @+t: Sx.Wasm.Numtype -> @+o: Sx.Wasm.Relop -> {pr(Sx.Wasm.Instr.relop{t, o}) == True{} : Bool} -> G(Sx.Wasm.Instr.relop{t, o})
    case 5n: @+a: Sx.Wasm.Numtype -> @+o: Sx.Wasm.Cvtop -> @+c: Sx.Wasm.Numtype -> {pr(Sx.Wasm.Instr.cvtop{a, o, c}) == True{} : Bool} -> G(Sx.Wasm.Instr.cvtop{a, o, c})
    case 14n: @+t: Maybe<&2, Sx.Wasm.Valtype> -> {pr(Sx.Wasm.Instr.select{t}) == True{} : Bool} -> G(Sx.Wasm.Instr.select{t})
    case 15n: @+i: U32 -> {pr(Sx.Wasm.Instr.local_get{i}) == True{} : Bool} -> G(Sx.Wasm.Instr.local_get{i})
    case 17n: @+i: U32 -> {pr(Sx.Wasm.Instr.local_tee{i}) == True{} : Bool} -> G(Sx.Wasm.Instr.local_tee{i})
    case _: Unit

def Instr.at.b_q(+idx: Nat, x: Sx.Wasm.Instr, -pr: Sx.Wasm.Instr -> Bool, -q: Sx.Wasm.Instr -> Bool, -G: Sx.Wasm.Instr -> Type,
  h: {pr(x) == True{} : Bool},
  e: {Instr.sees(Instr.mask_b(idx, pr)) == Instr.sees(Instr.def_b(q)) : Sx.Wasm.Instr -> Bool -> Type},
  hq: @+y: Sx.Wasm.Instr -> {q(y) == True{} : Bool} -> G(y),
  hit: Instr.HitB(idx, pr, G)) -> G(x):
  match x:
    case Sx.Wasm.Instr.const{+a}: at.b_to(idx, 0n, pr(Sx.Wasm.Instr.const{a}), q(Sx.Wasm.Instr.const{a}), G(Sx.Wasm.Instr.const{a}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.const{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.const{a}), {==}), hq(Sx.Wasm.Instr.const{a}), hit, f => t => f(a, t))
    case Sx.Wasm.Instr.unop{+a, +b}: at.b_to(idx, 1n, pr(Sx.Wasm.Instr.unop{a, b}), q(Sx.Wasm.Instr.unop{a, b}), G(Sx.Wasm.Instr.unop{a, b}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.unop{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.unop{a, b}), {==}), hq(Sx.Wasm.Instr.unop{a, b}), hit, f => t => f(a, b, t))
    case Sx.Wasm.Instr.binop{+a, +b}: at.b_to(idx, 2n, pr(Sx.Wasm.Instr.binop{a, b}), q(Sx.Wasm.Instr.binop{a, b}), G(Sx.Wasm.Instr.binop{a, b}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.binop{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.binop{a, b}), {==}), hq(Sx.Wasm.Instr.binop{a, b}), hit, f => t => f(a, b, t))
    case Sx.Wasm.Instr.eqz{+a}: rw.b(pr(Sx.Wasm.Instr.eqz{a}), q(Sx.Wasm.Instr.eqz{a}), G(Sx.Wasm.Instr.eqz{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.eqz{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.eqz{a}), {==}), hq(Sx.Wasm.Instr.eqz{a}))
    case Sx.Wasm.Instr.relop{+a, +b}: at.b_to(idx, 4n, pr(Sx.Wasm.Instr.relop{a, b}), q(Sx.Wasm.Instr.relop{a, b}), G(Sx.Wasm.Instr.relop{a, b}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.relop{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.relop{a, b}), {==}), hq(Sx.Wasm.Instr.relop{a, b}), hit, f => t => f(a, b, t))
    case Sx.Wasm.Instr.cvtop{+a, +b, +c}: at.b_to(idx, 5n, pr(Sx.Wasm.Instr.cvtop{a, b, c}), q(Sx.Wasm.Instr.cvtop{a, b, c}), G(Sx.Wasm.Instr.cvtop{a, b, c}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.cvtop{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.cvtop{a, b, c}), {==}), hq(Sx.Wasm.Instr.cvtop{a, b, c}), hit, f => t => f(a, b, c, t))
    case Sx.Wasm.Instr.vec{+a}: rw.b(pr(Sx.Wasm.Instr.vec{a}), q(Sx.Wasm.Instr.vec{a}), G(Sx.Wasm.Instr.vec{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.vec{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.vec{a}), {==}), hq(Sx.Wasm.Instr.vec{a}))
    case Sx.Wasm.Instr.ref_null{+a}: rw.b(pr(Sx.Wasm.Instr.ref_null{a}), q(Sx.Wasm.Instr.ref_null{a}), G(Sx.Wasm.Instr.ref_null{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.ref_null{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.ref_null{a}), {==}), hq(Sx.Wasm.Instr.ref_null{a}))
    case Sx.Wasm.Instr.ref_is_null{}: rw.b(pr(Sx.Wasm.Instr.ref_is_null{}), q(Sx.Wasm.Instr.ref_is_null{}), G(Sx.Wasm.Instr.ref_is_null{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.ref_is_null{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.ref_is_null{}), {==}), hq(Sx.Wasm.Instr.ref_is_null{}))
    case Sx.Wasm.Instr.ref_as_non_null{}: rw.b(pr(Sx.Wasm.Instr.ref_as_non_null{}), q(Sx.Wasm.Instr.ref_as_non_null{}), G(Sx.Wasm.Instr.ref_as_non_null{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.ref_as_non_null{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.ref_as_non_null{}), {==}), hq(Sx.Wasm.Instr.ref_as_non_null{}))
    case Sx.Wasm.Instr.ref_func{+a}: rw.b(pr(Sx.Wasm.Instr.ref_func{a}), q(Sx.Wasm.Instr.ref_func{a}), G(Sx.Wasm.Instr.ref_func{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.ref_func{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.ref_func{a}), {==}), hq(Sx.Wasm.Instr.ref_func{a}))
    case Sx.Wasm.Instr.nop{}: rw.b(pr(Sx.Wasm.Instr.nop{}), q(Sx.Wasm.Instr.nop{}), G(Sx.Wasm.Instr.nop{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.nop{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.nop{}), {==}), hq(Sx.Wasm.Instr.nop{}))
    case Sx.Wasm.Instr.unreachable{}: rw.b(pr(Sx.Wasm.Instr.unreachable{}), q(Sx.Wasm.Instr.unreachable{}), G(Sx.Wasm.Instr.unreachable{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.unreachable{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.unreachable{}), {==}), hq(Sx.Wasm.Instr.unreachable{}))
    case Sx.Wasm.Instr.drop{}: rw.b(pr(Sx.Wasm.Instr.drop{}), q(Sx.Wasm.Instr.drop{}), G(Sx.Wasm.Instr.drop{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.drop{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.drop{}), {==}), hq(Sx.Wasm.Instr.drop{}))
    case Sx.Wasm.Instr.select{+a}: at.b_to(idx, 14n, pr(Sx.Wasm.Instr.select{a}), q(Sx.Wasm.Instr.select{a}), G(Sx.Wasm.Instr.select{a}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.select{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.select{a}), {==}), hq(Sx.Wasm.Instr.select{a}), hit, f => t => f(a, t))
    case Sx.Wasm.Instr.local_get{+a}: at.b_to(idx, 15n, pr(Sx.Wasm.Instr.local_get{a}), q(Sx.Wasm.Instr.local_get{a}), G(Sx.Wasm.Instr.local_get{a}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.local_get{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.local_get{a}), {==}), hq(Sx.Wasm.Instr.local_get{a}), hit, f => t => f(a, t))
    case Sx.Wasm.Instr.local_set{+a}: rw.b(pr(Sx.Wasm.Instr.local_set{a}), q(Sx.Wasm.Instr.local_set{a}), G(Sx.Wasm.Instr.local_set{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.local_set{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.local_set{a}), {==}), hq(Sx.Wasm.Instr.local_set{a}))
    case Sx.Wasm.Instr.local_tee{+a}: at.b_to(idx, Nu.n17(), pr(Sx.Wasm.Instr.local_tee{a}), q(Sx.Wasm.Instr.local_tee{a}), G(Sx.Wasm.Instr.local_tee{a}), n => Instr.HitB(n, pr, G), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.local_tee{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.local_tee{a}), {==}), hq(Sx.Wasm.Instr.local_tee{a}), hit, f => t => f(a, t))
    case Sx.Wasm.Instr.global_get{+a}: rw.b(pr(Sx.Wasm.Instr.global_get{a}), q(Sx.Wasm.Instr.global_get{a}), G(Sx.Wasm.Instr.global_get{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.global_get{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.global_get{a}), {==}), hq(Sx.Wasm.Instr.global_get{a}))
    case Sx.Wasm.Instr.global_set{+a}: rw.b(pr(Sx.Wasm.Instr.global_set{a}), q(Sx.Wasm.Instr.global_set{a}), G(Sx.Wasm.Instr.global_set{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.global_set{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.global_set{a}), {==}), hq(Sx.Wasm.Instr.global_set{a}))
    case Sx.Wasm.Instr.table_get{+a}: rw.b(pr(Sx.Wasm.Instr.table_get{a}), q(Sx.Wasm.Instr.table_get{a}), G(Sx.Wasm.Instr.table_get{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_get{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_get{a}), {==}), hq(Sx.Wasm.Instr.table_get{a}))
    case Sx.Wasm.Instr.table_set{+a}: rw.b(pr(Sx.Wasm.Instr.table_set{a}), q(Sx.Wasm.Instr.table_set{a}), G(Sx.Wasm.Instr.table_set{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_set{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_set{a}), {==}), hq(Sx.Wasm.Instr.table_set{a}))
    case Sx.Wasm.Instr.table_size{+a}: rw.b(pr(Sx.Wasm.Instr.table_size{a}), q(Sx.Wasm.Instr.table_size{a}), G(Sx.Wasm.Instr.table_size{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_size{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_size{a}), {==}), hq(Sx.Wasm.Instr.table_size{a}))
    case Sx.Wasm.Instr.table_grow{+a}: rw.b(pr(Sx.Wasm.Instr.table_grow{a}), q(Sx.Wasm.Instr.table_grow{a}), G(Sx.Wasm.Instr.table_grow{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_grow{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_grow{a}), {==}), hq(Sx.Wasm.Instr.table_grow{a}))
    case Sx.Wasm.Instr.table_fill{+a}: rw.b(pr(Sx.Wasm.Instr.table_fill{a}), q(Sx.Wasm.Instr.table_fill{a}), G(Sx.Wasm.Instr.table_fill{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_fill{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_fill{a}), {==}), hq(Sx.Wasm.Instr.table_fill{a}))
    case Sx.Wasm.Instr.table_copy{+a, +b}: rw.b(pr(Sx.Wasm.Instr.table_copy{a, b}), q(Sx.Wasm.Instr.table_copy{a, b}), G(Sx.Wasm.Instr.table_copy{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_copy{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_copy{a, b}), {==}), hq(Sx.Wasm.Instr.table_copy{a, b}))
    case Sx.Wasm.Instr.table_init{+a, +b}: rw.b(pr(Sx.Wasm.Instr.table_init{a, b}), q(Sx.Wasm.Instr.table_init{a, b}), G(Sx.Wasm.Instr.table_init{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.table_init{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.table_init{a, b}), {==}), hq(Sx.Wasm.Instr.table_init{a, b}))
    case Sx.Wasm.Instr.elem_drop{+a}: rw.b(pr(Sx.Wasm.Instr.elem_drop{a}), q(Sx.Wasm.Instr.elem_drop{a}), G(Sx.Wasm.Instr.elem_drop{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.elem_drop{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.elem_drop{a}), {==}), hq(Sx.Wasm.Instr.elem_drop{a}))
    case Sx.Wasm.Instr.load{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.load{a, b, c}), q(Sx.Wasm.Instr.load{a, b, c}), G(Sx.Wasm.Instr.load{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.load{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.load{a, b, c}), {==}), hq(Sx.Wasm.Instr.load{a, b, c}))
    case Sx.Wasm.Instr.store{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.store{a, b, c}), q(Sx.Wasm.Instr.store{a, b, c}), G(Sx.Wasm.Instr.store{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.store{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.store{a, b, c}), {==}), hq(Sx.Wasm.Instr.store{a, b, c}))
    case Sx.Wasm.Instr.vload{+a, +b}: rw.b(pr(Sx.Wasm.Instr.vload{a, b}), q(Sx.Wasm.Instr.vload{a, b}), G(Sx.Wasm.Instr.vload{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.vload{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.vload{a, b}), {==}), hq(Sx.Wasm.Instr.vload{a, b}))
    case Sx.Wasm.Instr.vload_lane{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.vload_lane{a, b, c}), q(Sx.Wasm.Instr.vload_lane{a, b, c}), G(Sx.Wasm.Instr.vload_lane{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.vload_lane{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.vload_lane{a, b, c}), {==}), hq(Sx.Wasm.Instr.vload_lane{a, b, c}))
    case Sx.Wasm.Instr.vstore{+a}: rw.b(pr(Sx.Wasm.Instr.vstore{a}), q(Sx.Wasm.Instr.vstore{a}), G(Sx.Wasm.Instr.vstore{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.vstore{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.vstore{a}), {==}), hq(Sx.Wasm.Instr.vstore{a}))
    case Sx.Wasm.Instr.vstore_lane{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.vstore_lane{a, b, c}), q(Sx.Wasm.Instr.vstore_lane{a, b, c}), G(Sx.Wasm.Instr.vstore_lane{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.vstore_lane{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.vstore_lane{a, b, c}), {==}), hq(Sx.Wasm.Instr.vstore_lane{a, b, c}))
    case Sx.Wasm.Instr.memory_size{+a}: rw.b(pr(Sx.Wasm.Instr.memory_size{a}), q(Sx.Wasm.Instr.memory_size{a}), G(Sx.Wasm.Instr.memory_size{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.memory_size{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.memory_size{a}), {==}), hq(Sx.Wasm.Instr.memory_size{a}))
    case Sx.Wasm.Instr.memory_grow{+a}: rw.b(pr(Sx.Wasm.Instr.memory_grow{a}), q(Sx.Wasm.Instr.memory_grow{a}), G(Sx.Wasm.Instr.memory_grow{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.memory_grow{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.memory_grow{a}), {==}), hq(Sx.Wasm.Instr.memory_grow{a}))
    case Sx.Wasm.Instr.memory_fill{+a}: rw.b(pr(Sx.Wasm.Instr.memory_fill{a}), q(Sx.Wasm.Instr.memory_fill{a}), G(Sx.Wasm.Instr.memory_fill{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.memory_fill{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.memory_fill{a}), {==}), hq(Sx.Wasm.Instr.memory_fill{a}))
    case Sx.Wasm.Instr.memory_copy{+a, +b}: rw.b(pr(Sx.Wasm.Instr.memory_copy{a, b}), q(Sx.Wasm.Instr.memory_copy{a, b}), G(Sx.Wasm.Instr.memory_copy{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.memory_copy{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.memory_copy{a, b}), {==}), hq(Sx.Wasm.Instr.memory_copy{a, b}))
    case Sx.Wasm.Instr.memory_init{+a, +b}: rw.b(pr(Sx.Wasm.Instr.memory_init{a, b}), q(Sx.Wasm.Instr.memory_init{a, b}), G(Sx.Wasm.Instr.memory_init{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.memory_init{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.memory_init{a, b}), {==}), hq(Sx.Wasm.Instr.memory_init{a, b}))
    case Sx.Wasm.Instr.data_drop{+a}: rw.b(pr(Sx.Wasm.Instr.data_drop{a}), q(Sx.Wasm.Instr.data_drop{a}), G(Sx.Wasm.Instr.data_drop{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.data_drop{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.data_drop{a}), {==}), hq(Sx.Wasm.Instr.data_drop{a}))
    case Sx.Wasm.Instr.block{+a, +b}: rw.b(pr(Sx.Wasm.Instr.block{a, b}), q(Sx.Wasm.Instr.block{a, b}), G(Sx.Wasm.Instr.block{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.block{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.block{a, b}), {==}), hq(Sx.Wasm.Instr.block{a, b}))
    case Sx.Wasm.Instr.loop{+a, +b}: rw.b(pr(Sx.Wasm.Instr.loop{a, b}), q(Sx.Wasm.Instr.loop{a, b}), G(Sx.Wasm.Instr.loop{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.loop{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.loop{a, b}), {==}), hq(Sx.Wasm.Instr.loop{a, b}))
    case Sx.Wasm.Instr.if{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.if{a, b, c}), q(Sx.Wasm.Instr.if{a, b, c}), G(Sx.Wasm.Instr.if{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.if{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.if{a, b, c}), {==}), hq(Sx.Wasm.Instr.if{a, b, c}))
    case Sx.Wasm.Instr.try_table{+a, +b, +c}: rw.b(pr(Sx.Wasm.Instr.try_table{a, b, c}), q(Sx.Wasm.Instr.try_table{a, b, c}), G(Sx.Wasm.Instr.try_table{a, b, c}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.try_table{a, b, c}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.try_table{a, b, c}), {==}), hq(Sx.Wasm.Instr.try_table{a, b, c}))
    case Sx.Wasm.Instr.br{+a}: rw.b(pr(Sx.Wasm.Instr.br{a}), q(Sx.Wasm.Instr.br{a}), G(Sx.Wasm.Instr.br{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.br{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.br{a}), {==}), hq(Sx.Wasm.Instr.br{a}))
    case Sx.Wasm.Instr.br_if{+a}: rw.b(pr(Sx.Wasm.Instr.br_if{a}), q(Sx.Wasm.Instr.br_if{a}), G(Sx.Wasm.Instr.br_if{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.br_if{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.br_if{a}), {==}), hq(Sx.Wasm.Instr.br_if{a}))
    case Sx.Wasm.Instr.br_table{+a, +b}: rw.b(pr(Sx.Wasm.Instr.br_table{a, b}), q(Sx.Wasm.Instr.br_table{a, b}), G(Sx.Wasm.Instr.br_table{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.br_table{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.br_table{a, b}), {==}), hq(Sx.Wasm.Instr.br_table{a, b}))
    case Sx.Wasm.Instr.br_on_null{+a}: rw.b(pr(Sx.Wasm.Instr.br_on_null{a}), q(Sx.Wasm.Instr.br_on_null{a}), G(Sx.Wasm.Instr.br_on_null{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.br_on_null{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.br_on_null{a}), {==}), hq(Sx.Wasm.Instr.br_on_null{a}))
    case Sx.Wasm.Instr.br_on_non_null{+a}: rw.b(pr(Sx.Wasm.Instr.br_on_non_null{a}), q(Sx.Wasm.Instr.br_on_non_null{a}), G(Sx.Wasm.Instr.br_on_non_null{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.br_on_non_null{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.br_on_non_null{a}), {==}), hq(Sx.Wasm.Instr.br_on_non_null{a}))
    case Sx.Wasm.Instr.return{}: rw.b(pr(Sx.Wasm.Instr.return{}), q(Sx.Wasm.Instr.return{}), G(Sx.Wasm.Instr.return{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.return{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.return{}), {==}), hq(Sx.Wasm.Instr.return{}))
    case Sx.Wasm.Instr.call{+a}: rw.b(pr(Sx.Wasm.Instr.call{a}), q(Sx.Wasm.Instr.call{a}), G(Sx.Wasm.Instr.call{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.call{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.call{a}), {==}), hq(Sx.Wasm.Instr.call{a}))
    case Sx.Wasm.Instr.call_ref{+a}: rw.b(pr(Sx.Wasm.Instr.call_ref{a}), q(Sx.Wasm.Instr.call_ref{a}), G(Sx.Wasm.Instr.call_ref{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.call_ref{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.call_ref{a}), {==}), hq(Sx.Wasm.Instr.call_ref{a}))
    case Sx.Wasm.Instr.call_indirect{+a, +b}: rw.b(pr(Sx.Wasm.Instr.call_indirect{a, b}), q(Sx.Wasm.Instr.call_indirect{a, b}), G(Sx.Wasm.Instr.call_indirect{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.call_indirect{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.call_indirect{a, b}), {==}), hq(Sx.Wasm.Instr.call_indirect{a, b}))
    case Sx.Wasm.Instr.return_call{+a}: rw.b(pr(Sx.Wasm.Instr.return_call{a}), q(Sx.Wasm.Instr.return_call{a}), G(Sx.Wasm.Instr.return_call{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.return_call{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.return_call{a}), {==}), hq(Sx.Wasm.Instr.return_call{a}))
    case Sx.Wasm.Instr.return_call_ref{+a}: rw.b(pr(Sx.Wasm.Instr.return_call_ref{a}), q(Sx.Wasm.Instr.return_call_ref{a}), G(Sx.Wasm.Instr.return_call_ref{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.return_call_ref{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.return_call_ref{a}), {==}), hq(Sx.Wasm.Instr.return_call_ref{a}))
    case Sx.Wasm.Instr.return_call_indirect{+a, +b}: rw.b(pr(Sx.Wasm.Instr.return_call_indirect{a, b}), q(Sx.Wasm.Instr.return_call_indirect{a, b}), G(Sx.Wasm.Instr.return_call_indirect{a, b}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.return_call_indirect{a, b}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.return_call_indirect{a, b}), {==}), hq(Sx.Wasm.Instr.return_call_indirect{a, b}))
    case Sx.Wasm.Instr.throw{+a}: rw.b(pr(Sx.Wasm.Instr.throw{a}), q(Sx.Wasm.Instr.throw{a}), G(Sx.Wasm.Instr.throw{a}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.throw{a}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.throw{a}), {==}), hq(Sx.Wasm.Instr.throw{a}))
    case Sx.Wasm.Instr.throw_ref{}: rw.b(pr(Sx.Wasm.Instr.throw_ref{}), q(Sx.Wasm.Instr.throw_ref{}), G(Sx.Wasm.Instr.throw_ref{}), h, Vp.point(Sx.Wasm.Instr, Bool, Sx.Wasm.Instr.throw_ref{}, Instr.sees(Instr.mask_b(idx, pr)), Instr.sees(Instr.def_b(q)), e, q(Sx.Wasm.Instr.throw_ref{}), {==}), hq(Sx.Wasm.Instr.throw_ref{}))

def Instr.at.b(+idx: Nat, x: Sx.Wasm.Instr, -pr: Sx.Wasm.Instr -> Bool, -G: Sx.Wasm.Instr -> Type,
  h: {pr(x) == True{} : Bool},
  e: {Instr.sees(Instr.mask_b(idx, pr)) == Instr.sees(Instr.false()) : Sx.Wasm.Instr -> Bool -> Type},
  hit: Instr.HitB(idx, pr, G)) -> G(x):
  Instr.at.b_q(idx, x, pr, _ => False{}, G, h, e, y => f => K.ff(G(y), f), hit)
