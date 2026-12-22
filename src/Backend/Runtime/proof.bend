import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Program/impl.bend as Pg
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../WasmEmit/proof.bend as WEP
import ../Router/impl.bend as Rtr
import ./impl.bend as Rt

# Backend.Runtime.Proof
# =====================
#
# Formal decode and validation proofs for all 8 runtime function bodies
# (src/Backend/Runtime/impl.bend) and complete linked Wasm 3.0 modules
# (src/Backend/Router/impl.bend) against the canonical Wasm 3.0 binary
# decoder (src/Wasm/shared/decode.bend) and validator (src/Wasm/shared/valid.bend).

# Shorthand Wasm Syntax Constructors
# ----------------------------------

def RP.i32() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}

def RP.i64() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}

def RP.c32(n: U32) -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}

def RP.c64(lo: U32, hi: U32) -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Rt.Rt.u64(lo, hi)}}

def RP.c64n(n: U32) -> Sx.Wasm.Instr:
  RP.c64(n, 0)

def RP.wrap() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}

def RP.ext_u() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}

def RP.load64(align: U32, off: U32) -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, align, Rt.Rt.u64(off, 0)}}

def RP.store64(align: U32, off: U32) -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, align, Rt.Rt.u64(off, 0)}}

def RP.store32(off: U32) -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Rt.Rt.u64(off, 0)}}

def RP.load8u() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{0, 0, Word.zero(64n)}}

def RP.vload0() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.vload{Sx.Wasm.Vload.full{}, Sx.Wasm.Memarg{0, 0, Word.zero(64n)}}

# Expected Decoded Wasm.Code for All 8 Runtime Bodies
# ---------------------------------------------------

def RP.code.host_alloc() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64(), RP.i64()],
    [
      Sx.Wasm.Instr.local_get{0},
      RP.ext_u(),
      RP.c64n(7),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      RP.c64n(3),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
      Sx.Wasm.Instr.local_set{1},
      Sx.Wasm.Instr.local_get{1},
      Sx.Wasm.Instr.call{2},
      Sx.Wasm.Instr.local_tee{2},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.value{RP.i32()},
        [RP.c32(4294967295)],
        [
          Sx.Wasm.Instr.local_get{2},
          RP.c64n(8),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          RP.wrap()
        ]
      }
    ]
  }

def RP.code.host_run(entry_fn: U32) -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [],
    [
      RP.c32(0),
      Sx.Wasm.Instr.global_set{3},
      Sx.Wasm.Instr.local_get{0},
      RP.ext_u(),
      Sx.Wasm.Instr.local_get{1},
      RP.ext_u(),
      Sx.Wasm.Instr.call{entry_fn},
      Sx.Wasm.Instr.drop{},
      Sx.Wasm.Instr.global_get{3}
    ]
  }

def RP.code.rt_alloc() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64(), RP.i64(), RP.i64(), RP.i64(), RP.i32()],
    [
      Sx.Wasm.Instr.local_get{0},
      RP.c64n(1),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
      Sx.Wasm.Instr.local_tee{1},
      RP.c64n(8),
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}},
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [
          RP.c64n(64),
          Sx.Wasm.Instr.local_get{1},
          RP.c64n(3),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          Sx.Wasm.Instr.local_tee{1},
          RP.wrap(),
          RP.load64(3, 0),
          Sx.Wasm.Instr.local_tee{2},
          Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
          Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
          Sx.Wasm.Instr.if{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{1},
              RP.wrap(),
              Sx.Wasm.Instr.local_get{2},
              RP.wrap(),
              RP.load64(3, 8),
              RP.store64(3, 0),
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.return{}
            ],
            []
          }
        ],
        []
      },
      RP.c64n(8),
      Sx.Wasm.Instr.local_get{0},
      RP.c64n(3),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      Sx.Wasm.Instr.local_set{3},
      Sx.Wasm.Instr.global_get{0},
      Sx.Wasm.Instr.local_tee{2},
      Sx.Wasm.Instr.local_get{3},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
      Sx.Wasm.Instr.local_tee{4},
      Sx.Wasm.Instr.global_get{1},
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.local_get{4},
          Sx.Wasm.Instr.global_get{1},
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
          RP.c64n(65535),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          RP.c64n(16),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
          RP.wrap(),
          Sx.Wasm.Instr.local_tee{5},
          Sx.Wasm.Instr.memory_grow{0},
          RP.c32(4294967295),
          Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}},
          Sx.Wasm.Instr.if{
            Sx.Wasm.Blocktype.empty{},
            [RP.c64n(0), Sx.Wasm.Instr.return{}],
            []
          },
          Sx.Wasm.Instr.global_get{1},
          Sx.Wasm.Instr.local_get{5},
          RP.ext_u(),
          RP.c64n(16),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          Sx.Wasm.Instr.global_set{1}
        ],
        []
      },
      Sx.Wasm.Instr.local_get{4},
      Sx.Wasm.Instr.global_set{0},
      Sx.Wasm.Instr.local_get{2}
    ]
  }

def RP.code.rt_inc() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64()],
    [
      Sx.Wasm.Instr.local_get{0},
      RP.c64n(7),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Sx.Wasm.Instr.local_get{0},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}},
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.local_get{0},
          RP.wrap(),
          RP.load64(3, 0),
          Sx.Wasm.Instr.local_tee{1},
          RP.c64n(32),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
          Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
          Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
          Sx.Wasm.Instr.if{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{0},
              RP.wrap(),
              Sx.Wasm.Instr.local_get{1},
              RP.c64(0, 1),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.store64(3, 0)
            ],
            []
          }
        ],
        []
      },
      Sx.Wasm.Instr.local_get{0}
    ]
  }

def RP.code.rt_dec() -> Dc.Wasm.Code:
  WEP.WEP.spec_func_code(8n, Rt.Rt.bir.rt_dec_body())

def RP.code.rt_reuse_fb() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64(), RP.i64()],
    [
      Sx.Wasm.Instr.local_get{0},
      Sx.Wasm.Instr.call{4},
      Sx.Wasm.Instr.local_set{3},
      Sx.Wasm.Instr.local_get{1},
      RP.c64(65535, 0),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
      Sx.Wasm.Instr.call{2},
      Sx.Wasm.Instr.local_set{2},
      Sx.Wasm.Instr.local_get{2},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      RP.ext_u(),
      RP.wrap(),
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [
          RP.c32(1),
          Sx.Wasm.Instr.global_set{3},
          RP.c64n(0),
          Sx.Wasm.Instr.return{}
        ],
        [
          Sx.Wasm.Instr.local_get{2},
          RP.wrap(),
          Sx.Wasm.Instr.local_get{1},
          RP.store64(3, 0)
        ]
      },
      Sx.Wasm.Instr.local_get{2},
      Sx.Wasm.Instr.return{},
      RP.c64n(0)
    ]
  }

def RP.code.rt_v128_eq() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64(), RP.i64()],
    [
      Sx.Wasm.Instr.local_get{2},
      RP.c64(4294967280, 4294967295),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
      Sx.Wasm.Instr.local_set{4},
      Sx.Wasm.Instr.block{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.loop{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.local_get{4},
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
              Sx.Wasm.Instr.br_if{1},
              Sx.Wasm.Instr.local_get{0},
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.vload0(),
              Sx.Wasm.Instr.local_get{1},
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.vload0(),
              Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.relop{Dc.Wasm.i8x16(), Sx.Wasm.Relop.eq{}}},
              Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.all_true{Dc.Wasm.i8x16()}},
              Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
              Sx.Wasm.Instr.if{
                Sx.Wasm.Blocktype.empty{},
                [RP.c64n(0), Sx.Wasm.Instr.return{}],
                []
              },
              Sx.Wasm.Instr.local_get{3},
              RP.c64n(16),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              Sx.Wasm.Instr.local_set{3},
              Sx.Wasm.Instr.br{0}
            ]
          }
        ]
      },
      Sx.Wasm.Instr.block{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.loop{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
              Sx.Wasm.Instr.br_if{1},
              Sx.Wasm.Instr.local_get{0},
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.load8u(),
              Sx.Wasm.Instr.local_get{1},
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.load8u(),
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}},
              Sx.Wasm.Instr.if{
                Sx.Wasm.Blocktype.empty{},
                [RP.c64n(0), Sx.Wasm.Instr.return{}],
                []
              },
              Sx.Wasm.Instr.local_get{3},
              RP.c64n(1),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              Sx.Wasm.Instr.local_set{3},
              Sx.Wasm.Instr.br{0}
            ]
          }
        ]
      },
      RP.c64n(1)
    ]
  }

def RP.code.rt_hash64() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [RP.i64(), RP.i64(), RP.i64()],
    [
      RP.c64(656542357, 1367130551),
      Sx.Wasm.Instr.local_set{4},
      Sx.Wasm.Instr.local_get{1},
      RP.c64(4294967288, 4294967295),
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
      Sx.Wasm.Instr.local_set{3},
      Sx.Wasm.Instr.block{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.loop{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.local_get{3},
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
              Sx.Wasm.Instr.br_if{1},
              Sx.Wasm.Instr.local_get{4},
              Sx.Wasm.Instr.local_get{0},
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.load64(0, 0),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}},
              RP.c64(2135587861, 2654435769),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}},
              Sx.Wasm.Instr.local_set{4},
              Sx.Wasm.Instr.local_get{2},
              RP.c64n(8),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              Sx.Wasm.Instr.local_set{2},
              Sx.Wasm.Instr.br{0}
            ]
          }
        ]
      },
      Sx.Wasm.Instr.block{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.loop{
            Sx.Wasm.Blocktype.empty{},
            [
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.local_get{1},
              Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
              Sx.Wasm.Instr.br_if{1},
              Sx.Wasm.Instr.local_get{4},
              Sx.Wasm.Instr.local_get{0},
              Sx.Wasm.Instr.local_get{2},
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              RP.wrap(),
              RP.load8u(),
              RP.ext_u(),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}},
              RP.c64(2135587861, 2654435769),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}},
              Sx.Wasm.Instr.local_set{4},
              Sx.Wasm.Instr.local_get{2},
              RP.c64n(1),
              Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
              Sx.Wasm.Instr.local_set{2},
              Sx.Wasm.Instr.br{0}
            ]
          }
        ]
      },
      Sx.Wasm.Instr.local_get{4}
    ]
  }

# 1. Decode Proofs for All 7 Closed Runtime Bodies (zero trailing bytes, arbitrary extra fuel)
# --------------------------------------------------------------------------------------------

def RP.decode_host_alloc(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(20n, f), Rt.Rt.body.host_alloc()) ==
    Some{Dc.Wasm.Decoded{RP.code.host_alloc(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.decode_rt_alloc(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(71n, f), Rt.Rt.body.rt_alloc()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_alloc(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.decode_rt_inc(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(28n, f), Rt.Rt.body.rt_inc()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_inc(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.app_nil_r(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}: Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r}, List.append(&2, A, t, Nil{}), t, RP.app_nil_r(A, t))

def RP.rt_dec_fuel() -> Nat:
  2n+List.length(&2, Word(8n), Em.Emit.stmt(Rt.Rt.bir.rt_dec_body()))

def RP.rt_dec_fuel_le_body() ->
  {Nat.is_le(RP.rt_dec_fuel(), List.length(&2, Word(8n), Rt.Rt.body.rt_dec())) == True{} : Bool}:
  {==}

def RP.decode_rt_dec_exact() ->
  {Dc.Wasm.decode.code(RP.rt_dec_fuel(), Rt.Rt.body.rt_dec()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_dec(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  %RP.app_nil_r(Word(8n), Rt.Rt.body.rt_dec()) :
    {Dc.Wasm.decode.code(RP.rt_dec_fuel(), _) == Some{Dc.Wasm.Decoded{RP.code.rt_dec(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  WEP.WEP.func_body_round(1n, 8n, Rt.Rt.bir.rt_dec_body(), 0, Nil{}, {==}, {==})

def RP.decode_rt_reuse_fb(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(27n, f), Rt.Rt.body.rt_reuse_fb()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_reuse_fb(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.decode_rt_v128_eq(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(64n, f), Rt.Rt.body.rt_v128_eq()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_v128_eq(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.hash64_seed_bytes() -> List<&2, Word(8n)>:
  [
    Em.Emit.b(149), Em.Emit.b(149), Em.Emit.b(136), Em.Emit.b(185), Em.Emit.b(242),
    Em.Emit.b(182), Em.Emit.b(176), Em.Emit.b(190), Em.Emit.b(209), Em.Emit.b(0)
  ]

def RP.hash64_mul_bytes() -> List<&2, Word(8n)>:
  [
    Em.Emit.b(149), Em.Emit.b(248), Em.Emit.b(169), Em.Emit.b(250), Em.Emit.b(151),
    Em.Emit.b(183), Em.Emit.b(222), Em.Emit.b(155), Em.Emit.b(158), Em.Emit.b(127)
  ]

def RP.hash64_seed_eq() ->
  {Em.Emit.sleb64(Rt.Rt.u64(656542357, 1367130551)) == RP.hash64_seed_bytes() : List<&2, Word(8n)>}:
  {==}

def RP.hash64_mul_eq() ->
  {Em.Emit.sleb64(Rt.Rt.u64(2135587861, 2654435769)) == RP.hash64_mul_bytes() : List<&2, Word(8n)>}:
  {==}

def RP.hash64_loop2_bytes() -> List<&2, Word(8n)>:
  Em.Emit.concat([
    [
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(45), Em.Emit.b(0), Em.Emit.b(0), Em.Emit.b(173),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    RP.hash64_mul_bytes(),
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11),
      Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(11)
    ]
  ])

def RP.hash64_loop1_bytes() -> List<&2, Word(8n)>:
  Em.Emit.concat([
    [
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(0), Em.Emit.b(0),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    RP.hash64_mul_bytes(),
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11)
    ],
    RP.hash64_loop2_bytes()
  ])

def RP.hash64_instr_bytes() -> List<&2, Word(8n)>:
  Em.Emit.concat([
    [Em.Emit.b(66)],
    RP.hash64_seed_bytes(),
    [Em.Emit.b(33), Em.Emit.b(4)],
    [Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(120), Em.Emit.b(131), Em.Emit.b(33), Em.Emit.b(3)],
    RP.hash64_loop1_bytes()
  ])

def RP.hash64_raw_body() -> List<&2, Word(8n)>:
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(3), Em.Emit.b(126)], RP.hash64_instr_bytes()))

def RP.hash64_body_from(seed: List<&2, Word(8n)>, +mul: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(1), Em.Emit.b(3), Em.Emit.b(126)], Em.Emit.concat([
    [Em.Emit.b(66)], seed, [Em.Emit.b(33), Em.Emit.b(4)],
    [Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(120), Em.Emit.b(131), Em.Emit.b(33), Em.Emit.b(3)],
    [
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(3), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(41), Em.Emit.b(0), Em.Emit.b(0),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    mul,
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(8), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11),
      Em.Emit.b(2), Em.Emit.b(64), Em.Emit.b(3), Em.Emit.b(64),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(90), Em.Emit.b(13), Em.Emit.b(1),
        Em.Emit.b(32), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(124), Em.Emit.b(167), Em.Emit.b(45), Em.Emit.b(0), Em.Emit.b(0), Em.Emit.b(173),
        Em.Emit.b(133), Em.Emit.b(66)
    ],
    mul,
    [
        Em.Emit.b(126), Em.Emit.b(33), Em.Emit.b(4),
        Em.Emit.b(32), Em.Emit.b(2), Em.Emit.b(66), Em.Emit.b(1), Em.Emit.b(124), Em.Emit.b(33), Em.Emit.b(2),
        Em.Emit.b(12), Em.Emit.b(0),
      Em.Emit.b(11), Em.Emit.b(11),
      Em.Emit.b(32), Em.Emit.b(4), Em.Emit.b(11)
    ]
  ])))

def RP.hash64_body_eq() -> {Rt.Rt.body.rt_hash64() == RP.hash64_raw_body() : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Em.Emit.sleb64(Rt.Rt.u64(656542357, 1367130551)), RP.hash64_seed_bytes(), RP.hash64_seed_eq()) :
    {RP.hash64_body_from(_, Em.Emit.sleb64(Rt.Rt.u64(2135587861, 2654435769))) == RP.hash64_raw_body() : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, Em.Emit.sleb64(Rt.Rt.u64(2135587861, 2654435769)), RP.hash64_mul_bytes(), RP.hash64_mul_eq()) :
    {RP.hash64_body_from(RP.hash64_seed_bytes(), _) == RP.hash64_raw_body() : List<&2, Word(8n)>}
  {==}

def RP.hash64_acc1() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_set{3},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
    RP.c64(4294967288, 4294967295),
    Sx.Wasm.Instr.local_get{1},
    Sx.Wasm.Instr.local_set{4},
    RP.c64(656542357, 1367130551)
  ]

def RP.hash64_loop1_instr() -> Sx.Wasm.Instr:
  Sx.Wasm.Instr.block{
    Sx.Wasm.Blocktype.empty{},
    [
      Sx.Wasm.Instr.loop{
        Sx.Wasm.Blocktype.empty{},
        [
          Sx.Wasm.Instr.local_get{2},
          Sx.Wasm.Instr.local_get{3},
          Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
          Sx.Wasm.Instr.br_if{1},
          Sx.Wasm.Instr.local_get{4},
          Sx.Wasm.Instr.local_get{0},
          Sx.Wasm.Instr.local_get{2},
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          RP.wrap(),
          RP.load64(0, 0),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.xor{}},
          RP.c64(2135587861, 2654435769),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.mul{}},
          Sx.Wasm.Instr.local_set{4},
          Sx.Wasm.Instr.local_get{2},
          RP.c64n(8),
          Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
          Sx.Wasm.Instr.local_set{2},
          Sx.Wasm.Instr.br{0}
        ]
      }
    ]
  }

def RP.hash64_acc2() -> List<&2, Sx.Wasm.Instr>:
  Con{RP.hash64_loop1_instr(), RP.hash64_acc1()}

def RP.code_body(c: Dc.Wasm.Code) -> List<&2, Sx.Wasm.Instr>:
  match c:
    case Dc.Wasm.Code{_, body}:
      body

def RP.hash64_body_instrs() -> List<&2, Sx.Wasm.Instr>:
  RP.code_body(RP.code.rt_hash64())

def RP.decode_rt_hash64_hdr(+fuel: Nat) ->
  {Dc.Wasm.decode.code(fuel, RP.hash64_raw_body()) ==
    Dc.Wasm.decode.whole(Dc.Wasm.Code,
      Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code,
        b => Dc.Wasm.Code{[RP.i64(), RP.i64(), RP.i64()], b},
        Dc.Wasm.decode.instrs.go(fuel, RP.hash64_instr_bytes(), Nil{}, Nil{})),
      Nil{}) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  {==}

def RP.decode_rt_hash64_p1(+fuel: Nat) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(6n, fuel), RP.hash64_instr_bytes(), Nil{}, Nil{}) ==
    Dc.Wasm.decode.instrs.go(fuel, RP.hash64_loop1_bytes(), RP.hash64_acc1(), Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  {==}

def RP.decode_rt_hash64_p2(+fuel: Nat) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(23n, fuel), RP.hash64_loop1_bytes(), RP.hash64_acc1(), Nil{}) ==
    Dc.Wasm.decode.instrs.go(fuel, RP.hash64_loop2_bytes(), RP.hash64_acc2(), Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  {==}

def RP.decode_rt_hash64_p3(+f: Nat) ->
  {Dc.Wasm.decode.instrs.go(Nat.add(26n, f), RP.hash64_loop2_bytes(), RP.hash64_acc2(), Nil{}) ==
    Some{Dc.Wasm.Decoded{RP.hash64_body_instrs(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  {==}

def RP.decode_rt_hash64(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(55n, f), Rt.Rt.body.rt_hash64()) ==
    Some{Dc.Wasm.Decoded{RP.code.rt_hash64(), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  +eh = Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.code(Nat.add(55n, f), Rt.Rt.body.rt_hash64()),
    Dc.Wasm.decode.code(Nat.add(55n, f), RP.hash64_raw_body()),
    Dc.Wasm.decode.whole(Dc.Wasm.Code,
      Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code,
        b => Dc.Wasm.Code{[RP.i64(), RP.i64(), RP.i64()], b},
        Dc.Wasm.decode.instrs.go(Nat.add(55n, f), RP.hash64_instr_bytes(), Nil{}, Nil{})),
      Nil{}),
    Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
      bs => Dc.Wasm.decode.code(Nat.add(55n, f), bs),
      Rt.Rt.body.rt_hash64(), RP.hash64_raw_body(), RP.hash64_body_eq()),
    RP.decode_rt_hash64_hdr(Nat.add(55n, f)))
  +ei = Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
    Dc.Wasm.decode.instrs.go(Nat.add(55n, f), RP.hash64_instr_bytes(), Nil{}, Nil{}),
    Dc.Wasm.decode.instrs.go(Nat.add(49n, f), RP.hash64_loop1_bytes(), RP.hash64_acc1(), Nil{}),
    Some{Dc.Wasm.Decoded{RP.hash64_body_instrs(), Nil{}}},
    RP.decode_rt_hash64_p1(Nat.add(49n, f)),
    Equal.trans(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
      Dc.Wasm.decode.instrs.go(Nat.add(49n, f), RP.hash64_loop1_bytes(), RP.hash64_acc1(), Nil{}),
      Dc.Wasm.decode.instrs.go(Nat.add(26n, f), RP.hash64_loop2_bytes(), RP.hash64_acc2(), Nil{}),
      Some{Dc.Wasm.Decoded{RP.hash64_body_instrs(), Nil{}}},
      RP.decode_rt_hash64_p2(Nat.add(26n, f)),
      RP.decode_rt_hash64_p3(f)))
  Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.code(Nat.add(55n, f), Rt.Rt.body.rt_hash64()),
    Dc.Wasm.decode.whole(Dc.Wasm.Code,
      Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code,
        b => Dc.Wasm.Code{[RP.i64(), RP.i64(), RP.i64()], b},
        Dc.Wasm.decode.instrs.go(Nat.add(55n, f), RP.hash64_instr_bytes(), Nil{}, Nil{})),
      Nil{}),
    Some{Dc.Wasm.Decoded{RP.code.rt_hash64(), Nil{}}},
    eh,
    Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
      m => Dc.Wasm.decode.whole(Dc.Wasm.Code,
        Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code,
          b => Dc.Wasm.Code{[RP.i64(), RP.i64(), RP.i64()], b}, m), Nil{}),
      Dc.Wasm.decode.instrs.go(Nat.add(55n, f), RP.hash64_instr_bytes(), Nil{}, Nil{}),
      Some{Dc.Wasm.Decoded{RP.hash64_body_instrs(), Nil{}}},
      ei))

# 2. Universal Decode Proof for Rt.body.host_run(entry_fn) for ANY entry_fn: U32
# ------------------------------------------------------------------------------

def RP.T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def RP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, h) : RP.T(_); Unit{}))

def RP.bool_and_t(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def RP.bool_and_f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def RP.bool_or_f(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def RP.u32_word(v: U32) -> Word(32n):
  match v:
    case U32{w}:
      w

def RP.cmp_fin_eq_bit(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {a == b : Bool}:
  match a b c:
    case _ _ LT{}:
      RP.ft({a == b : Bool}, h)
    case _ _ GT{}:
      RP.ft({a == b : Bool}, h)
    case True{} True{} EQ{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case True{} False{} EQ{}:
      RP.ft({True{} == False{} : Bool}, h)
    case False{} True{} EQ{}:
      RP.ft({False{} == True{} : Bool}, h)

def RP.cmp_fin_eq_rest(a: Bool, b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      RP.ft({False{} == True{} : Bool}, h)
    case GT{}:
      RP.ft({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}

def RP.word_eq_zero(n: Nat, w: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}) ->
  {w == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          +r = Word.cmp(p, t, Word.zero(p))
          %Equal.sym(Bool, a, False{}, RP.cmp_fin_eq_bit(a, False{}, r, h)) : {WCon{_, t} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
          %Equal.sym(Word(p), t, Word.zero(p), RP.word_eq_zero(p, t, RP.cmp_fin_eq_rest(a, False{}, r, h))) :
            {WCon{False{}, _} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
          {==}

def RP.word_cat_same(n: Nat, +m: Nat, a: Word(n), b: Word(m)) ->
  {Dc.Wasm.word.cat(n, m, a, b) == Sd.Word.cat(n, m, a, b) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{h, w},
            Dc.Wasm.word.cat(p, m, t, b), Sd.Word.cat(p, m, t, b), RP.word_cat_same(p, m, t, b))

def RP.word_pad_is_cat(n: Nat, +m: Nat, w: Word(n)) ->
  {Sd.Word.pad(n, m, w) == Sd.Word.cat(n, m, w, Word.zero(m)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{h, r},
            Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, t, Word.zero(m)), RP.word_pad_is_cat(p, m, t))

def RP.word_split_cat(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{h, r},
            Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t, RP.word_split_cat(p, m, t))

def RP.word_bit_push(n: Nat, +c: Bool, w: Word(n)) ->
  {Dc.Wasm.word.bit(1n+n, Sd.Word.push(n, c, w), n) == c : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{_, t}:
          RP.word_bit_push(p, c, t)

def RP.word_low7_push(+c: Bool, w: Word(7n)) ->
  {Sd.Word.low(7n, 1n, Sd.Word.push(7n, c, w)) == w : Word(7n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def RP.byte_and127(w: Word(32n)) ->
  {Em.Emit.b(U32.and(U32{w}, 127)) == Sd.Word.push(7n, False{}, Sd.Word.low(7n, 25n, w)) : Word(8n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, _}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, RP.bool_and_t(b0)) : {WCon{_, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, RP.bool_and_t(b1)) : {WCon{b0, WCon{_, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, RP.bool_and_t(b2)) : {WCon{b0, WCon{b1, WCon{_, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, RP.bool_and_t(b3)) : {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, RP.bool_and_t(b4)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, RP.bool_and_t(b5)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b6, True{}), b6, RP.bool_and_t(b6)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{Bool.and(b7, False{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b7, False{}), False{}, RP.bool_and_f(b7)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{_, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{False{}, WNil{}}}}}}}}} : Word(8n)}
      {==}

def RP.byte_or128_and127(w: Word(32n)) ->
  {Em.Emit.b(U32.or(U32.and(U32{w}, 127), 128)) == Sd.Word.push(7n, True{}, Sd.Word.low(7n, 25n, w)) : Word(8n)}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, _}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b0, True{}), b0, RP.bool_and_t(b0)) : {WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b1, True{}), False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b1, True{}), b1, RP.bool_and_t(b1)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b2, True{}), False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b2, True{}), b2, RP.bool_and_t(b2)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b3, True{}), False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b3, True{}), b3, RP.bool_and_t(b3)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b4, True{}), False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b4, True{}), b4, RP.bool_and_t(b4)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b5, True{}), False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b5, True{}), b5, RP.bool_and_t(b5)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b6, True{}), False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b6, True{}), b6, RP.bool_and_t(b6)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(_, False{}), WCon{Bool.or(Bool.and(b7, False{}), True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.and(b7, False{}), False{}, RP.bool_and_f(b7)) : {WCon{Bool.or(b0, False{}), WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{Bool.or(_, True{}), WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b0, False{}), b0, RP.bool_or_f(b0)) : {WCon{_, WCon{Bool.or(b1, False{}), WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b1, False{}), b1, RP.bool_or_f(b1)) : {WCon{b0, WCon{_, WCon{Bool.or(b2, False{}), WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b2, False{}), b2, RP.bool_or_f(b2)) : {WCon{b0, WCon{b1, WCon{_, WCon{Bool.or(b3, False{}), WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b3, False{}), b3, RP.bool_or_f(b3)) : {WCon{b0, WCon{b1, WCon{b2, WCon{_, WCon{Bool.or(b4, False{}), WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b4, False{}), b4, RP.bool_or_f(b4)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{_, WCon{Bool.or(b5, False{}), WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b5, False{}), b5, RP.bool_or_f(b5)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{_, WCon{Bool.or(b6, False{}), WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(Bool, Bool.or(b6, False{}), b6, RP.bool_or_f(b6)) : {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{_, WCon{True{}, WNil{}}}}}}}}} == WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{True{}, WNil{}}}}}}}}} : Word(8n)}
      {==}

def RP.shr_pad_zero(n: Nat) -> {Word.shr.pad(n, Word.zero(n)) == Word.zero(1n+n) : Word(1n+n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(1n+p), Word(2n+p), r => WCon{False{}, r},
        Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), RP.shr_pad_zero(p))

def RP.shr_pad_resize(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == Sd.Word.resize(n, 1n+n, w) : Word(1n+n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(1n+p), Word(2n+p), r => WCon{h, r},
            Word.shr.pad(p, t), Sd.Word.resize(p, 1n+p, t), RP.shr_pad_resize(p, t))

def RP.shr_pad_resize_ge(a: Nat, +k: Nat, w: Word(a)) ->
  {Word.shr.pad(Nat.add(a, k), Sd.Word.resize(a, Nat.add(a, k), w)) == Sd.Word.resize(a, 1n+Nat.add(a, k), w) : Word(1n+Nat.add(a, k))}:
  match a k:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+kp:
      match w:
        case WNil{}:
          RP.shr_pad_zero(1n+kp)
    case 1n+ap _:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(1n+Nat.add(ap, k)), Word(2n+Nat.add(ap, k)), r => WCon{h, r},
            Word.shr.pad(Nat.add(ap, k), Sd.Word.resize(ap, Nat.add(ap, k), t)),
            Sd.Word.resize(ap, 1n+Nat.add(ap, k), t), RP.shr_pad_resize_ge(ap, k, t))

def RP.resize_to_pad(a: Nat, +b: Nat, w: Word(a)) ->
  {Sd.Word.resize(a, Nat.add(a, b), w) == Sd.Word.pad(a, b, w) : Word(Nat.add(a, b))}:
  match a b:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+bp:
      match w:
        case WNil{}:
          {==}
    case 1n+ap _:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(ap, b)), Word(1n+Nat.add(ap, b)), r => WCon{h, r},
            Sd.Word.resize(ap, Nat.add(ap, b), t), Sd.Word.pad(ap, b, t), RP.resize_to_pad(ap, b, t))

def RP.u32_shrn7(w: Word(32n)) ->
  {U32.shrn(U32{w}, 7n) == U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, w))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, +hi}}}}}}}:
      +p1 = Word.shr.pad(25n, hi)
      +p2 = Word.shr.pad(26n, p1)
      +p3 = Word.shr.pad(27n, p2)
      +p4 = Word.shr.pad(28n, p3)
      +p5 = Word.shr.pad(29n, p4)
      +p6 = Word.shr.pad(30n, p5)
      +e1 = RP.shr_pad_resize(25n, hi)
      +e2 = Equal.trans(Word(27n), p2, Word.shr.pad(26n, Sd.Word.resize(25n, 26n, hi)), Sd.Word.resize(25n, 27n, hi),
        Equal.cong(Word(26n), Word(27n), x => Word.shr.pad(26n, x), p1, Sd.Word.resize(25n, 26n, hi), e1),
        RP.shr_pad_resize_ge(25n, 1n, hi))
      +e3 = Equal.trans(Word(28n), p3, Word.shr.pad(27n, Sd.Word.resize(25n, 27n, hi)), Sd.Word.resize(25n, 28n, hi),
        Equal.cong(Word(27n), Word(28n), x => Word.shr.pad(27n, x), p2, Sd.Word.resize(25n, 27n, hi), e2),
        RP.shr_pad_resize_ge(25n, 2n, hi))
      +e4 = Equal.trans(Word(29n), p4, Word.shr.pad(28n, Sd.Word.resize(25n, 28n, hi)), Sd.Word.resize(25n, 29n, hi),
        Equal.cong(Word(28n), Word(29n), x => Word.shr.pad(28n, x), p3, Sd.Word.resize(25n, 28n, hi), e3),
        RP.shr_pad_resize_ge(25n, 3n, hi))
      +e5 = Equal.trans(Word(30n), p5, Word.shr.pad(29n, Sd.Word.resize(25n, 29n, hi)), Sd.Word.resize(25n, 30n, hi),
        Equal.cong(Word(29n), Word(30n), x => Word.shr.pad(29n, x), p4, Sd.Word.resize(25n, 29n, hi), e4),
        RP.shr_pad_resize_ge(25n, 4n, hi))
      +e6 = Equal.trans(Word(31n), p6, Word.shr.pad(30n, Sd.Word.resize(25n, 30n, hi)), Sd.Word.resize(25n, 31n, hi),
        Equal.cong(Word(30n), Word(31n), x => Word.shr.pad(30n, x), p5, Sd.Word.resize(25n, 30n, hi), e5),
        RP.shr_pad_resize_ge(25n, 5n, hi))
      +e7 = Equal.trans(Word(32n), Word.shr.pad(31n, p6), Sd.Word.resize(25n, 32n, hi), Sd.Word.pad(25n, 7n, hi),
        Equal.trans(Word(32n), Word.shr.pad(31n, p6), Word.shr.pad(31n, Sd.Word.resize(25n, 31n, hi)), Sd.Word.resize(25n, 32n, hi),
          Equal.cong(Word(31n), Word(32n), x => Word.shr.pad(31n, x), p6, Sd.Word.resize(25n, 31n, hi), e6),
          RP.shr_pad_resize_ge(25n, 6n, hi)),
        RP.resize_to_pad(25n, 7n, hi))
      Equal.cong(Word(32n), U32, x => U32{x}, Word.shr.pad(31n, p6), Sd.Word.pad(25n, 7n, hi), e7)

def RP.pad_eq_zero(a: Nat, +b: Nat, w: Word(a), +h: {Sd.Word.pad(a, b, w) == Word.zero(Nat.add(a, b)) : Word(Nat.add(a, b))}) ->
  {w == Word.zero(a) : Word(a)}:
  match a:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+ap):
      match w:
        case WCon{+c, +t}:
          +hb = Equal.cong(Word(1n+Nat.add(ap, b)), Bool, x => Dc.Wasm.word.bit(1n+Nat.add(ap, b), x, 0n),
            WCon{c, Sd.Word.pad(ap, b, t)}, WCon{False{}, Word.zero(Nat.add(ap, b))}, h)
          +ht = Equal.cong(Word(1n+Nat.add(ap, b)), Word(Nat.add(ap, b)), x => Sd.Word.high(1n, Nat.add(ap, b), x),
            WCon{c, Sd.Word.pad(ap, b, t)}, WCon{False{}, Word.zero(Nat.add(ap, b))}, h)
          %Equal.sym(Bool, c, False{}, hb) : {WCon{_, t} == WCon{False{}, Word.zero(ap)} : Word(1n+ap)}
          %Equal.sym(Word(ap), t, Word.zero(ap), RP.pad_eq_zero(ap, b, t, ht)) :
            {WCon{False{}, _} == WCon{False{}, Word.zero(ap)} : Word(1n+ap)}
          {==}

def RP.resize_zero(a: Nat, m: Nat) -> {Sd.Word.resize(a, m, Word.zero(a)) == Word.zero(m) : Word(m)}:
  match a m:
    case _ 0n:
      {==}
    case 0n 1n+mp:
      {==}
    case 1n+ap 1n+mp:
      Equal.cong(Word(mp), Word(1n+mp), r => WCon{False{}, r},
        Sd.Word.resize(ap, mp, Word.zero(ap)), Word.zero(mp), RP.resize_zero(ap, mp))

def RP.resize_same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{h, r},
            Sd.Word.resize(p, p, t), t, RP.resize_same(p, t))

def RP.resize_pad(a: Nat, +b: Nat, m: Nat, w: Word(a)) ->
  {Sd.Word.resize(Nat.add(a, b), m, Sd.Word.pad(a, b, w)) == Sd.Word.resize(a, m, w) : Word(m)}:
  match a m:
    case 0n 0n:
      match w:
        case WNil{}:
          RP.resize_zero(b, 0n)
    case 0n 1n+mp:
      match w:
        case WNil{}:
          RP.resize_zero(b, 1n+mp)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+mp:
      match w:
        case WCon{h, t}:
          Equal.cong(Word(mp), Word(1n+mp), r => WCon{h, r},
            Sd.Word.resize(Nat.add(ap, b), mp, Sd.Word.pad(ap, b, t)),
            Sd.Word.resize(ap, mp, t), RP.resize_pad(ap, b, mp, t))

def RP.resize_cat(k: Nat, +a: Nat, +b: Nat, lo: Word(k), hi: Word(a)) ->
  {Sd.Word.resize(Nat.add(k, a), Nat.add(k, b), Sd.Word.cat(k, a, lo, hi)) ==
    Sd.Word.cat(k, b, lo, Sd.Word.resize(a, b, hi)) : Word(Nat.add(k, b))}:
  match k:
    case 0n:
      match lo:
        case WNil{}:
          {==}
    case 1n+kp:
      match lo:
        case WCon{h, t}:
          Equal.cong(Word(Nat.add(kp, b)), Word(1n+Nat.add(kp, b)), r => WCon{h, r},
            Sd.Word.resize(Nat.add(kp, a), Nat.add(kp, b), Sd.Word.cat(kp, a, t, hi)),
            Sd.Word.cat(kp, b, t, Sd.Word.resize(a, b, hi)), RP.resize_cat(kp, a, b, t, hi))

def RP.fit_pad(n: Nat, +m: Nat, w: Word(n)) ->
  {Dc.Wasm.word.fit(Nat.add(n, m), n, w) == Some{Sd.Word.pad(n, m, w)} : Maybe<&2, Word(Nat.add(n, m))>}:
  match n m:
    case 0n 0n:
      match w:
        case WNil{}:
          {==}
    case 0n 1n+mp:
      match w:
        case WNil{}:
          {==}
    case 1n+np _:
      match w:
        case WCon{h, t}:
          %Equal.sym(Maybe<&2, Word(Nat.add(np, m))>, Dc.Wasm.word.fit(Nat.add(np, m), np, t),
            Some{Sd.Word.pad(np, m, t)}, RP.fit_pad(np, m, t)) :
            {Dc.Wasm.word.con(Nat.add(np, m), h, _) == Some{WCon{h, Sd.Word.pad(np, m, t)}} : Maybe<&2, Word(1n+Nat.add(np, m))>}
          {==}

def RP.uleb_step_if(
  +f: Nat, +p: Nat, +w: Word(32n), +rest: List<&2, Word(8n)>, z: Bool,
  ez: {U32.is_zero(U32.shrn(U32{w}, 7n)) == z : Bool},
  ih: {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n),
        Em.Emit.uleb.if(z, U32.and(U32{w}, 127), u => Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n))), rest)) ==
      Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match z:
    case True{}:
      +lo7 = Sd.Word.low(7n, 25n, w)
      +hi25 = Sd.Word.high(7n, 25n, w)
      +b = Em.Emit.b(U32.and(U32{w}, 127))
      %Equal.sym(Word(8n), b, Sd.Word.push(7n, False{}, lo7), RP.byte_and127(w)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Dc.Wasm.byte.is_last(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, _)), rest,
          r => Dc.Wasm.decode.leb.more(p, _, Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Bool, Dc.Wasm.word.bit(8n, Sd.Word.push(7n, False{}, lo7), 7n), False{}, RP.word_bit_push(7n, False{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Bool.not(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, Sd.Word.push(7n, False{}, lo7))), rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(7n), Sd.Word.low(7n, 1n, Sd.Word.push(7n, False{}, lo7)), lo7, RP.word_low7_push(False{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), True{}, Dc.Wasm.word.fit(8n+p, 7n, _), rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Word(8n+p)>, Dc.Wasm.word.fit(8n+p, 7n, lo7), Some{Sd.Word.pad(7n, 1n+p, lo7)}, RP.fit_pad(7n, 1n+p, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), True{}, _, rest,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, False{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      +ez2 = Equal.trans(Bool, U32.is_zero(U32{Sd.Word.pad(25n, 7n, hi25)}), U32.is_zero(U32.shrn(U32{w}, 7n)), True{},
        Equal.cong(U32, Bool, u => U32.is_zero(u), U32{Sd.Word.pad(25n, 7n, hi25)}, U32.shrn(U32{w}, 7n),
          Equal.sym(U32, U32.shrn(U32{w}, 7n), U32{Sd.Word.pad(25n, 7n, hi25)}, RP.u32_shrn7(w))),
        ez)
      +hhi = RP.pad_eq_zero(25n, 7n, hi25, RP.word_eq_zero(32n, Sd.Word.pad(25n, 7n, hi25), ez2))
      +hw = Equal.trans(Word(32n), w, Sd.Word.cat(7n, 25n, lo7, hi25), Sd.Word.cat(7n, 25n, lo7, Word.zero(25n)),
        Equal.sym(Word(32n), Sd.Word.cat(7n, 25n, lo7, hi25), w, RP.word_split_cat(7n, 25n, w)),
        Equal.cong(Word(25n), Word(32n), x => Sd.Word.cat(7n, 25n, lo7, x), hi25, Word.zero(25n), hhi))
      +hr = Equal.trans(Word(8n+p), Sd.Word.resize(32n, 8n+p, w),
        Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n))),
        Sd.Word.pad(7n, 1n+p, lo7),
        Equal.cong(Word(32n), Word(8n+p), x => Sd.Word.resize(32n, 8n+p, x), w, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n)), hw),
        Equal.trans(Word(8n+p), Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, Word.zero(25n))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, Word.zero(25n))),
          Sd.Word.pad(7n, 1n+p, lo7),
          RP.resize_cat(7n, 25n, 1n+p, lo7, Word.zero(25n)),
          Equal.trans(Word(8n+p), Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, Word.zero(25n))),
            Sd.Word.cat(7n, 1n+p, lo7, Word.zero(1n+p)),
            Sd.Word.pad(7n, 1n+p, lo7),
            Equal.cong(Word(1n+p), Word(8n+p), x => Sd.Word.cat(7n, 1n+p, lo7, x),
              Sd.Word.resize(25n, 1n+p, Word.zero(25n)), Word.zero(1n+p), RP.resize_zero(25n, 1n+p)),
            Equal.sym(Word(8n+p), Sd.Word.pad(7n, 1n+p, lo7), Sd.Word.cat(7n, 1n+p, lo7, Word.zero(1n+p)), RP.word_pad_is_cat(7n, 1n+p, lo7)))))
      Equal.cong(Word(8n+p), Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
        Sd.Word.pad(7n, 1n+p, lo7), Sd.Word.resize(32n, 8n+p, w),
        Equal.sym(Word(8n+p), Sd.Word.resize(32n, 8n+p, w), Sd.Word.pad(7n, 1n+p, lo7), hr))
    case False{}:
      +lo7 = Sd.Word.low(7n, 25n, w)
      +hi25 = Sd.Word.high(7n, 25n, w)
      +b = Em.Emit.b(U32.or(U32.and(U32{w}, 127), 128))
      +tail = List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(U32{w}, 7n)), rest)
      %Equal.sym(Word(8n), b, Sd.Word.push(7n, True{}, lo7), RP.byte_or128_and127(w)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Dc.Wasm.byte.is_last(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, _)), tail,
          r => Dc.Wasm.decode.leb.more(p, _, Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Bool, Dc.Wasm.word.bit(8n, Sd.Word.push(7n, True{}, lo7), 7n), True{}, RP.word_bit_push(7n, True{}, lo7)) :
        {Dc.Wasm.decode.leb.if(Word(8n+p), Bool.not(_), Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, Sd.Word.push(7n, True{}, lo7))), tail,
          r => Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, True{}, lo7), Dc.Wasm.decode.uleb(1n+p, r))) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>, Dc.Wasm.decode.uleb(1n+p, tail),
        Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n))), rest}}, ih) :
        {Dc.Wasm.decode.leb.more(p, Sd.Word.push(7n, True{}, lo7), _) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(7n), Sd.Word.low(7n, 1n, Sd.Word.push(7n, True{}, lo7)), lo7, RP.word_low7_push(True{}, lo7)) :
        {Some{Dc.Wasm.Decoded{Dc.Wasm.word.cat(7n, 1n+p, _, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))), rest}} ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, w), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      +ew2 = Equal.cong(U32, Word(32n), u => RP.u32_word(u), U32.shrn(U32{w}, 7n), U32{Sd.Word.pad(25n, 7n, hi25)}, RP.u32_shrn7(w))
      +er2 = Equal.trans(Word(1n+p), Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n))),
        Sd.Word.resize(32n, 1n+p, Sd.Word.pad(25n, 7n, hi25)), Sd.Word.resize(25n, 1n+p, hi25),
        Equal.cong(Word(32n), Word(1n+p), x => Sd.Word.resize(32n, 1n+p, x), RP.u32_word(U32.shrn(U32{w}, 7n)), Sd.Word.pad(25n, 7n, hi25), ew2),
        RP.resize_pad(25n, 7n, 1n+p, hi25))
      +efin = Equal.trans(Word(8n+p),
        Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))),
        Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
        Sd.Word.resize(32n, 8n+p, w),
        Equal.trans(Word(8n+p),
          Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
          RP.word_cat_same(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))),
          Equal.cong(Word(1n+p), Word(8n+p), x => Sd.Word.cat(7n, 1n+p, lo7, x),
            Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n))), Sd.Word.resize(25n, 1n+p, hi25), er2)),
        Equal.trans(Word(8n+p),
          Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)),
          Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, hi25)),
          Sd.Word.resize(32n, 8n+p, w),
          Equal.sym(Word(8n+p), Sd.Word.resize(32n, 8n+p, Sd.Word.cat(7n, 25n, lo7, hi25)),
            Sd.Word.cat(7n, 1n+p, lo7, Sd.Word.resize(25n, 1n+p, hi25)), RP.resize_cat(7n, 25n, 1n+p, lo7, hi25)),
          Equal.cong(Word(32n), Word(8n+p), x => Sd.Word.resize(32n, 8n+p, x), Sd.Word.cat(7n, 25n, lo7, hi25), w,
            RP.word_split_cat(7n, 25n, w))))
      Equal.cong(Word(8n+p), Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
        Dc.Wasm.word.cat(7n, 1n+p, lo7, Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(U32{w}, 7n)))),
        Sd.Word.resize(32n, 8n+p, w), efin)

def RP.uleb_step(
  +f: Nat, +p: Nat, +v: U32, +rest: List<&2, Word(8n)>,
  ih: {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(f, U32.shrn(v, 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 1n+p, RP.u32_word(U32.shrn(v, 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.uleb(8n+p, List.append(&2, Word(8n), Em.Emit.uleb.go(1n+f, v), rest)) ==
      Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 8n+p, RP.u32_word(v)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match v:
    case U32{+w}:
      RP.uleb_step_if(f, p, w, rest, U32.is_zero(U32.shrn(U32{w}, 7n)), {==}, ih)

def RP.high7_pad(+a: Nat, +b: Nat, w: Word(7n+a)) ->
  {Sd.Word.high(7n, Nat.add(a, b), Sd.Word.pad(7n+a, b, w)) == Sd.Word.pad(a, b, Sd.Word.high(7n, a, w)) : Word(Nat.add(a, b))}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}:
      {==}

def RP.resize_resize(a: Nat, +b: Nat, +c: Nat, w: Word(a)) ->
  {Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)) ==
    Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w) : Word(Nat.add(Nat.add(a, b), c))}:
  match a b c w:
    case 0n 0n 0n WNil{}:
      {==}
    case 0n 0n 1n+_ WNil{}:
      {==}
    case 0n 1n+bp _ WNil{}:
      RP.resize_zero(1n+bp, 1n+Nat.add(bp, c))
    case 1n+ap _ _ WCon{h, t}:
      Equal.cong(Word(Nat.add(Nat.add(ap, b), c)), Word(1n+Nat.add(Nat.add(ap, b), c)), r => WCon{h, r},
        Sd.Word.resize(Nat.add(ap, b), Nat.add(Nat.add(ap, b), c), Sd.Word.resize(ap, Nat.add(ap, b), t)),
        Sd.Word.resize(ap, Nat.add(Nat.add(ap, b), c), t), RP.resize_resize(ap, b, c, t))

def RP.pad_pad_fixed(+a: Nat, +b: Nat, +c: Nat, +w: Word(a)) ->
  {Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)) == Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w) : Word(Nat.add(Nat.add(a, b), c))}:
  Equal.trans(Word(Nat.add(Nat.add(a, b), c)),
    Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)),
    Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
    Sd.Word.resize(a, Nat.add(Nat.add(a, b), c), w),
    Equal.trans(Word(Nat.add(Nat.add(a, b), c)),
      Sd.Word.pad(Nat.add(a, b), c, Sd.Word.pad(a, b, w)),
      Sd.Word.pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)),
      Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
      Equal.cong(Word(Nat.add(a, b)), Word(Nat.add(Nat.add(a, b), c)), x => Sd.Word.pad(Nat.add(a, b), c, x),
        Sd.Word.pad(a, b, w), Sd.Word.resize(a, Nat.add(a, b), w),
        Equal.sym(Word(Nat.add(a, b)), Sd.Word.resize(a, Nat.add(a, b), w), Sd.Word.pad(a, b, w), RP.resize_to_pad(a, b, w))),
      Equal.sym(Word(Nat.add(Nat.add(a, b), c)),
        Sd.Word.resize(Nat.add(a, b), Nat.add(Nat.add(a, b), c), Sd.Word.resize(a, Nat.add(a, b), w)),
        Sd.Word.pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)),
        RP.resize_to_pad(Nat.add(a, b), c, Sd.Word.resize(a, Nat.add(a, b), w)))),
    RP.resize_resize(a, b, c, w))

def RP.high7_add(+b: Nat, +c: Nat, w: Word(7n+Nat.add(b, c))) ->
  {Sd.Word.high(b, c, Sd.Word.high(7n, Nat.add(b, c), w)) == Sd.Word.high(7n+b, c, w) : Word(c)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}:
      {==}

def RP.u32_shrn28(+w: Word(32n)) ->
  {U32.shrn(U32.shrn(U32.shrn(U32.shrn(U32{w}, 7n), 7n), 7n), 7n) == U32{Sd.Word.pad(4n, 28n, Sd.Word.high(28n, 4n, w))} : U32}:
  +v1 = U32.shrn(U32{w}, 7n)
  +v2 = U32.shrn(v1, 7n)
  +v3 = U32.shrn(v2, 7n)
  +v4 = U32.shrn(v3, 7n)
  +h1 = Sd.Word.high(7n, 25n, w)
  +e1 = RP.u32_shrn7(w)
  +e2 = Equal.trans(U32, v2, U32.shrn(U32{Sd.Word.pad(25n, 7n, h1)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v1, U32{Sd.Word.pad(25n, 7n, h1)}, e1),
    RP.u32_shrn7(Sd.Word.pad(25n, 7n, h1)))
  +h2 = Sd.Word.high(7n, 18n, h1)
  +eh1 = RP.high7_pad(18n, 7n, h1)
  +ep2 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2)), Sd.Word.resize(18n, 32n, h2), Sd.Word.pad(18n, 14n, h2),
    RP.pad_pad_fixed(18n, 7n, 7n, h2), RP.resize_to_pad(18n, 14n, h2))
  +e2b = Equal.trans(U32, v2, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2))}, U32{Sd.Word.pad(18n, 14n, h2)},
    Equal.trans(U32, v2, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2))}, e2,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(25n, 7n, h1)), Sd.Word.pad(18n, 7n, h2), eh1)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(18n, 7n, h2)), Sd.Word.pad(18n, 14n, h2), ep2))
  +e3 = Equal.trans(U32, v3, U32.shrn(U32{Sd.Word.pad(18n, 14n, h2)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v2, U32{Sd.Word.pad(18n, 14n, h2)}, e2b),
    RP.u32_shrn7(Sd.Word.pad(18n, 14n, h2)))
  +h3 = Sd.Word.high(7n, 11n, h2)
  +eh2 = RP.high7_pad(11n, 14n, h2)
  +ep3 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3)), Sd.Word.resize(11n, 32n, h3), Sd.Word.pad(11n, 21n, h3),
    RP.pad_pad_fixed(11n, 14n, 7n, h3), RP.resize_to_pad(11n, 21n, h3))
  +e3b = Equal.trans(U32, v3, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3))}, U32{Sd.Word.pad(11n, 21n, h3)},
    Equal.trans(U32, v3, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3))}, e3,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(18n, 14n, h2)), Sd.Word.pad(11n, 14n, h3), eh2)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(11n, 14n, h3)), Sd.Word.pad(11n, 21n, h3), ep3))
  +e4 = Equal.trans(U32, v4, U32.shrn(U32{Sd.Word.pad(11n, 21n, h3)}, 7n),
    U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)))},
    Equal.cong(U32, U32, x => U32.shrn(x, 7n), v3, U32{Sd.Word.pad(11n, 21n, h3)}, e3b),
    RP.u32_shrn7(Sd.Word.pad(11n, 21n, h3)))
  +h4 = Sd.Word.high(7n, 4n, h3)
  +eh3 = RP.high7_pad(4n, 21n, h3)
  +ep4 = Equal.trans(Word(32n), Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4)), Sd.Word.resize(4n, 32n, h4), Sd.Word.pad(4n, 28n, h4),
    RP.pad_pad_fixed(4n, 21n, 7n, h4), RP.resize_to_pad(4n, 28n, h4))
  +e4b = Equal.trans(U32, v4, U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4))}, U32{Sd.Word.pad(4n, 28n, h4)},
    Equal.trans(U32, v4, U32{Sd.Word.pad(25n, 7n, Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)))},
      U32{Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4))}, e4,
      Equal.cong(Word(25n), U32, x => U32{Sd.Word.pad(25n, 7n, x)},
        Sd.Word.high(7n, 25n, Sd.Word.pad(11n, 21n, h3)), Sd.Word.pad(4n, 21n, h4), eh3)),
    Equal.cong(Word(32n), U32, x => U32{x}, Sd.Word.pad(25n, 7n, Sd.Word.pad(4n, 21n, h4)), Sd.Word.pad(4n, 28n, h4), ep4))
  %RP.high7_add(21n, 4n, w) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  %RP.high7_add(14n, 4n, h1) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  %RP.high7_add(7n, 4n, h2) : {v4 == U32{Sd.Word.pad(4n, 28n, _)} : U32}
  e4b

def RP.uleb_last4_pad(h4: Word(4n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32{Sd.Word.pad(4n, 28n, h4)}), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, Sd.Word.pad(4n, 28n, h4)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}:
  match h4:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WNil{}}}}}:
      %Equal.sym(Bool, Bool.and(a0, True{}), a0, RP.bool_and_t(a0)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{_, WCon{Bool.and(a1, True{}), WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a1, True{}), a1, RP.bool_and_t(a1)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{_, WCon{Bool.and(a2, True{}), WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a2, True{}), a2, RP.bool_and_t(a2)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{a1, WCon{_, WCon{Bool.and(a3, True{}), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      %Equal.sym(Bool, Bool.and(a3, True{}), a3, RP.bool_and_t(a3)) : {Dc.Wasm.decode.uleb(4n, Con{WCon{a0, WCon{a1, WCon{a2, WCon{_, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}, rest}) == Some{Dc.Wasm.Decoded{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}, rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      {==}

def RP.uleb_last4(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n)), rest)) ==
    Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, RP.u32_word(U32.shrn(U32.shrn(U32.shrn(U32.shrn(v, 7n), 7n), 7n), 7n))), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}:
  match v:
    case U32{+w}:
      +v4 = U32.shrn(U32.shrn(U32.shrn(U32.shrn(U32{w}, 7n), 7n), 7n), 7n)
      +h4 = Sd.Word.high(28n, 4n, w)
      %Equal.sym(U32, v4, U32{Sd.Word.pad(4n, 28n, h4)}, RP.u32_shrn28(w)) :
        {Dc.Wasm.decode.uleb(4n, List.append(&2, Word(8n), Em.Emit.uleb.go(1n, _), rest)) ==
          Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 4n, RP.u32_word(_)), rest}} : Maybe<&2, Dc.Wasm.Decoded<Word(4n)>>}
      RP.uleb_last4_pad(h4, rest)

def RP.uleb_round(+v: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(v), rest)) ==
    Some{Dc.Wasm.Decoded{v, rest}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match v:
    case U32{+w}:
      +v1 = U32.shrn(U32{w}, 7n)
      +v2 = U32.shrn(v1, 7n)
      +v3 = U32.shrn(v2, 7n)
      +e = RP.uleb_step(4n, 24n, U32{w}, rest,
        RP.uleb_step(3n, 17n, v1, rest,
          RP.uleb_step(2n, 10n, v2, rest,
            RP.uleb_step(1n, 3n, v3, rest, RP.uleb_last4(U32{w}, rest)))))
      +ew = Equal.trans(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
        Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(U32{w}), rest)),
        Some{Dc.Wasm.Decoded{Sd.Word.resize(32n, 32n, w), rest}},
        Some{Dc.Wasm.Decoded{w, rest}},
        e,
        Equal.cong(Word(32n), Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>, x => Some{Dc.Wasm.Decoded{x, rest}},
          Sd.Word.resize(32n, 32n, w), w, RP.resize_same(32n, w)))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
        Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), Em.Emit.uleb(U32{w}), rest)),
        Some{Dc.Wasm.Decoded{w, rest}}, ew) :
        {Dc.Wasm.decode.map(Word(32n), U32, x => U32{x}, _) == Some{Dc.Wasm.Decoded{U32{w}, rest}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      {==}

def RP.uleb_len_le_if(
  +f: Nat, last: Bool, +b: U32, +r: U32,
  ih: {Nat.is_le(List.length(&2, Word(8n), Em.Emit.uleb.go(f, r)), f) == True{} : Bool}
) -> {Nat.is_le(List.length(&2, Word(8n), Em.Emit.uleb.if(last, b, u => Em.Emit.uleb.go(f, r))), 1n+f) == True{} : Bool}:
  match f last:
    case 0n True{}:
      {==}
    case 1n+_ True{}:
      {==}
    case _ False{}:
      ih

def RP.uleb_len_le(fuel: Nat, +v: U32) ->
  {Nat.is_le(List.length(&2, Word(8n), Em.Emit.uleb.go(fuel, v)), fuel) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      RP.uleb_len_le_if(f, U32.is_zero(U32.shrn(v, 7n)), U32.and(v, 127), U32.shrn(v, 7n),
        RP.uleb_len_le(f, U32.shrn(v, 7n)))

def RP.host_run_suffix() -> List<&2, Word(8n)>:
  [Em.Emit.b(26), Em.Emit.b(35), Em.Emit.b(3), Em.Emit.b(11)]

def RP.host_run_bytes(u: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Em.Emit.sized(Em.Emit.cat([Em.Emit.b(0)], Em.Emit.concat([
    [
      Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(36), Em.Emit.b(3),
      Em.Emit.b(32), Em.Emit.b(0), Em.Emit.b(173),
      Em.Emit.b(32), Em.Emit.b(1), Em.Emit.b(173),
      Em.Emit.b(16)
    ],
    u,
    RP.host_run_suffix()
  ])))

def RP.host_run_rev_prefix() -> List<&2, Sx.Wasm.Instr>:
  [
    RP.ext_u(),
    Sx.Wasm.Instr.local_get{1},
    RP.ext_u(),
    Sx.Wasm.Instr.local_get{0},
    Sx.Wasm.Instr.global_set{3},
    RP.c32(0)
  ]

def RP.decode_host_run_step(
  +f: Nat, +entry_fn: U32, +bs: List<&2, Word(8n)>,
  +hbs: {Dc.Wasm.decode.u32(bs) == Some{Dc.Wasm.Decoded{entry_fn, RP.host_run_suffix()}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
) -> {Dc.Wasm.decode.whole(Dc.Wasm.Code,
        Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Nil{}, b},
          Dc.Wasm.decode.instrs.then(
            Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, Dc.Wasm.decode.u32(bs), i => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.call{i}, r)),
            RP.host_run_rev_prefix(), Nil{},
            r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(3n, f), r, ys, st2))),
        Nil{}) == Some{Dc.Wasm.Decoded{RP.code.host_run(entry_fn), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(bs), Some{Dc.Wasm.Decoded{entry_fn, RP.host_run_suffix()}}, hbs) :
    {Dc.Wasm.decode.whole(Dc.Wasm.Code,
      Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Nil{}, b},
        Dc.Wasm.decode.instrs.then(
          Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r => Dc.Wasm.decode.as(Sx.Wasm.Instr.call{i}, r)),
          RP.host_run_rev_prefix(), Nil{},
          r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(3n, f), r, ys, st2))),
      Nil{}) == Some{Dc.Wasm.Decoded{RP.code.host_run(entry_fn), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
  {==}

def RP.decode_host_run_u(
  +f: Nat, +entry_fn: U32, u: List<&2, Word(8n)>,
  +hu: {Dc.Wasm.decode.u32(List.append(&2, Word(8n), u, RP.host_run_suffix())) ==
        Some{Dc.Wasm.Decoded{entry_fn, RP.host_run_suffix()}} : Maybe<&2, Dc.Wasm.Decoded<U32>>},
  +hlen: {Nat.is_le(List.length(&2, Word(8n), u), 5n) == True{} : Bool}
) -> {Dc.Wasm.decode.code(Nat.add(10n, f), RP.host_run_bytes(u)) ==
      Some{Dc.Wasm.Decoded{RP.code.host_run(entry_fn), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match u:
    case Nil{}:
      RP.decode_host_run_step(f, entry_fn, RP.host_run_suffix(), hu)
    case Con{+b0, Nil{}}:
      RP.decode_host_run_step(f, entry_fn, Con{b0, RP.host_run_suffix()}, hu)
    case Con{+b0, Con{+b1, Nil{}}}:
      RP.decode_host_run_step(f, entry_fn, Con{b0, Con{b1, RP.host_run_suffix()}}, hu)
    case Con{+b0, Con{+b1, Con{+b2, Nil{}}}}:
      RP.decode_host_run_step(f, entry_fn, Con{b0, Con{b1, Con{b2, RP.host_run_suffix()}}}, hu)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Nil{}}}}}:
      RP.decode_host_run_step(f, entry_fn, Con{b0, Con{b1, Con{b2, Con{b3, RP.host_run_suffix()}}}}, hu)
    case Con{+b0, Con{+b1, Con{+b2, Con{+b3, Con{+b4, Nil{}}}}}}:
      RP.decode_host_run_step(f, entry_fn, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, RP.host_run_suffix()}}}}}, hu)
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, rest}}}}}}:
      RP.ft({Dc.Wasm.decode.code(Nat.add(10n, f), RP.host_run_bytes(Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, rest}}}}}})) ==
             Some{Dc.Wasm.Decoded{RP.code.host_run(entry_fn), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, hlen)

# Universal theorem: Rt.body.host_run(entry_fn) decodes cleanly with zero trailing bytes for EVERY entry_fn: U32
def RP.decode_host_run(+f: Nat, +entry_fn: U32) ->
  {Dc.Wasm.decode.code(Nat.add(10n, f), Rt.Rt.body.host_run(entry_fn)) ==
    Some{Dc.Wasm.Decoded{RP.code.host_run(entry_fn), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  RP.decode_host_run_u(f, entry_fn, Em.Emit.uleb(entry_fn),
    RP.uleb_round(entry_fn, RP.host_run_suffix()),
    RP.uleb_len_le(5n, entry_fn))

def RP.decode_host_run_8(+f: Nat) ->
  {Dc.Wasm.decode.code(Nat.add(10n, f), Rt.Rt.body.host_run(8)) ==
    Some{Dc.Wasm.Decoded{RP.code.host_run(8), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  RP.decode_host_run(f, 8)

# 3. Validation Proofs for All 8 Runtime Bodies (under generalized Em.Emit.link context)
# --------------------------------------------------------------------------------------

def RP.ft_i32_1() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[RP.i32()], [RP.i32()]}

def RP.ft_i32_2() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[RP.i32(), RP.i32()], [RP.i32()]}

def RP.ft_i64_0() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[], [RP.i64()]}

def RP.ft_i64_1() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[RP.i64()], [RP.i64()]}

def RP.ft_i64_2() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[RP.i64(), RP.i64()], [RP.i64()]}

def RP.ft_i64_3() -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{[RP.i64(), RP.i64(), RP.i64()], [RP.i64()]}

def RP.base_types() -> List<&2, Sx.Wasm.Functype>:
  [RP.ft_i32_1(), RP.ft_i32_2(), RP.ft_i64_0(), RP.ft_i64_1(), RP.ft_i64_2(), RP.ft_i64_3()]

def RP.base_globals() -> List<&2, Sx.Wasm.Globaltype>:
  [
    Sx.Wasm.Globaltype{True{}, RP.i64()},
    Sx.Wasm.Globaltype{True{}, RP.i64()},
    Sx.Wasm.Globaltype{True{}, RP.i64()},
    Sx.Wasm.Globaltype{True{}, RP.i32()}
  ]

def RP.ctx(
  extra_types: List<&2, Sx.Wasm.Functype>,
  canon: List<&2, U32>,
  extra_funcs: List<&2, U32>,
  tables: List<&2, Sx.Wasm.Tabletype>,
  lim: Sx.Wasm.Limits,
  extra_mems: List<&2, Sx.Wasm.Memtype>,
  extra_globals: List<&2, Sx.Wasm.Globaltype>,
  tags: List<&2, U32>,
  elems: List<&2, Sx.Wasm.Valtype>,
  datas: U32,
  refs: List<&2, U32>
) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{
    List.append(&2, Sx.Wasm.Functype, RP.base_types(), extra_types),
    canon,
    List.append(&2, U32, Rt.Rt.type_indices(), extra_funcs),
    tables,
    Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, lim}, extra_mems},
    List.append(&2, Sx.Wasm.Globaltype, RP.base_globals(), extra_globals),
    tags,
    elems,
    datas,
    refs,
    [],
    []
  }

def RP.valid_code(+c: Vd.Wasm.Ctx, ty: U32, code: Dc.Wasm.Code) -> Bool:
  match code:
    case Dc.Wasm.Code{locals, body}:
      Vd.Wasm.valid.is_func.of(c, Vd.Wasm.valid.functype(c, ty), locals, body)

def RP.valid_host_alloc(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 0, RP.code.host_alloc()) == True{} : Bool}:
  {==}

def RP.valid_func_of_ctx_func(c: Vd.Wasm.Ctx, rs: List<&2, Sx.Wasm.Valtype>, m: Maybe<&2, U32>) ->
  {Vd.Wasm.valid.func.of(Vd.Wasm.Ctx.func(c, rs), m) == Vd.Wasm.valid.func.of(c, m) : Maybe<&2, Sx.Wasm.Functype>}:
  match c m:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} None{}:
      {==}
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} Some{_}:
      {==}

def RP.valid_func_ctx_func(c: Vd.Wasm.Ctx, +rs: List<&2, Sx.Wasm.Valtype>, +x: U32) ->
  {Vd.Wasm.valid.func(Vd.Wasm.Ctx.func(c, rs), x) == Vd.Wasm.valid.func(c, x) : Maybe<&2, Sx.Wasm.Functype>}:
  match c:
    case Vd.Wasm.Ctx{+ts, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +rt}:
      RP.valid_func_of_ctx_func(Vd.Wasm.Ctx{ts, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, rt}, rs, Vd.Wasm.at(U32, fs, x))

def RP.valid_host_run(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>,
  +entry_fn: U32,
  +hf: {Vd.Wasm.valid.func(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), entry_fn) ==
        Some{RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 1, RP.code.host_run(entry_fn)) == True{} : Bool}:
  +c = RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf)
  +c1 = Vd.Wasm.Ctx.func(c, [RP.i32()])
  +hf1 = Equal.trans(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.func(c1, entry_fn), Vd.Wasm.valid.func(c, entry_fn), Some{RP.ft_i64_2()},
    RP.valid_func_ctx_func(c, [RP.i32()], entry_fn), hf)
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{
    [Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i64()}],
    False{},
    [Vd.Wasm.Local{True{}, RP.i32()}, Vd.Wasm.Local{True{}, RP.i32()}]
  }
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c1, entry_fn), Some{RP.ft_i64_2()}, hf1) :
    {Vd.Wasm.valid.is_end(c,
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Vd.Wasm.valid.apply(c1, _, s0),
        e => Vd.Wasm.valid.go([Sx.Wasm.Instr.drop{}, Sx.Wasm.Instr.global_get{3}], c1, e)),
      [RP.i32()]) == True{} : Bool}
  {==}

def RP.valid_host_run_8(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, Con{4, ef}, tb, lim, em, eg, tg, el, dt, rf), 1, RP.code.host_run(8)) == True{} : Bool}:
  RP.valid_host_run(et, cn, Con{4, ef}, tb, lim, em, eg, tg, el, dt, rf, 8, {==})

# Structured validation composition helpers (strict syntactic matching so Lean 4 never re-unfolds Wasm.valid.go)

def RP.valid_go_nil(+c: Vd.Wasm.Ctx, +s: Vd.Wasm.Stack) ->
  {Vd.Wasm.valid.go([], c, s) == Some{s} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_go_c64n(
  +c: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>, +n: U32
) -> {Vd.Wasm.valid.go([RP.c64n(n)], c, Vd.Wasm.Stack{vals, poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_go_xs(
  +xs1: List<&2, Sx.Wasm.Instr>, +xs2: List<&2, Sx.Wasm.Instr>,
  +c: Vd.Wasm.Ctx, +s: Vd.Wasm.Stack, +res: Maybe<&2, Vd.Wasm.Stack>,
  hx: {xs1 == xs2 : List<&2, Sx.Wasm.Instr>},
  h: {Vd.Wasm.valid.go(xs2, c, s) == res : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(xs1, c, s) == res : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(List<&2, Sx.Wasm.Instr>, xs1, xs2, hx) : {Vd.Wasm.valid.go(_, c, s) == res : Maybe<&2, Vd.Wasm.Stack>}
  h

def RP.valid_go_cast(
  +xs: List<&2, Sx.Wasm.Instr>, +c1: Vd.Wasm.Ctx, +c2: Vd.Wasm.Ctx,
  +s1: Vd.Wasm.Stack, +s2: Vd.Wasm.Stack, +res: Maybe<&2, Vd.Wasm.Stack>,
  ec: {c1 == c2 : Vd.Wasm.Ctx},
  es: {s1 == s2 : Vd.Wasm.Stack},
  h: {Vd.Wasm.valid.go(xs, c2, s2) == res : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(xs, c1, s1) == res : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Vd.Wasm.Ctx, c1, c2, ec) : {Vd.Wasm.valid.go(xs, _, s1) == res : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Vd.Wasm.Stack, s1, s2, es) : {Vd.Wasm.valid.go(xs, c2, _) == res : Maybe<&2, Vd.Wasm.Stack>}
  h

def RP.is_end_of(
  +c: Vd.Wasm.Ctx, +rs: List<&2, Sx.Wasm.Valtype>,
  +m: Maybe<&2, Vd.Wasm.Stack>, +s: Vd.Wasm.Stack,
  e: {m == Some{s} : Maybe<&2, Vd.Wasm.Stack>},
  h: {Vd.Wasm.valid.is_end(c, Some{s}, rs) == True{} : Bool}
) -> {Vd.Wasm.valid.is_end(c, m, rs) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, m, Some{s}, e) : {Vd.Wasm.valid.is_end(c, _, rs) == True{} : Bool}
  h

def RP.valid_code_direct(
  +c: Vd.Wasm.Ctx, +ty: U32, +code: Dc.Wasm.Code,
  +ps: List<&2, Sx.Wasm.Valtype>, +rs: List<&2, Sx.Wasm.Valtype>,
  +locals: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +sf: Vd.Wasm.Stack,
  hc: {code == Dc.Wasm.Code{locals, body} : Dc.Wasm.Code},
  hft: {Vd.Wasm.valid.functype(c, ty) == Some{Sx.Wasm.Functype{ps, rs}} : Maybe<&2, Sx.Wasm.Functype>},
  hl: {Vd.Wasm.valid.is_vals_ok(Vd.Wasm.Ctx.ntypes(c), locals) == True{} : Bool},
  hgo: {Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(c, rs),
          Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(ps, True{}), Vd.Wasm.valid.locals(locals, False{}))}) ==
        Some{sf} : Maybe<&2, Vd.Wasm.Stack>},
  hend: {Vd.Wasm.valid.is_end(c, Some{sf}, rs) == True{} : Bool}
) -> {RP.valid_code(c, ty, code) == True{} : Bool}:
  %Equal.sym(Dc.Wasm.Code, code, Dc.Wasm.Code{locals, body}, hc) : {RP.valid_code(c, ty, _) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(c, ty), Some{Sx.Wasm.Functype{ps, rs}}, hft) :
    {Vd.Wasm.valid.is_func.of(c, _, locals, body) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(Vd.Wasm.Ctx.ntypes(c), locals), True{}, hl) :
    {(_ && Vd.Wasm.valid.is_end(c,
      Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(c, rs),
        Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(ps, True{}), Vd.Wasm.valid.locals(locals, False{}))}),
      rs)) == True{} : Bool}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(c, rs),
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(ps, True{}), Vd.Wasm.valid.locals(locals, False{}))}),
    Some{sf}, hgo) :
    {Vd.Wasm.valid.is_end(c, _, rs) == True{} : Bool}
  hend

def RP.valid_go_if_empty(
  +c: Vd.Wasm.Ctx, +d: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  +th: List<&2, Sx.Wasm.Instr>, +el: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  hd: {Vd.Wasm.Ctx.label(c, []) == d : Vd.Wasm.Ctx},
  ht: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(th, d, Vd.Wasm.Stack{[], False{}, locs}), []) == True{} : Bool},
  he: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(el, d, Vd.Wasm.Stack{[], False{}, locs}), []) == True{} : Bool}
) -> {Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, th, el}, rest}, c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i32()}, vals}, poly, locs}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}:
  +b: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, locs}
  %Equal.sym(Vd.Wasm.Ctx, Vd.Wasm.Ctx.label(c, []), d, hd) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(_, Vd.Wasm.valid.go(th, _, b), []) && Vd.Wasm.valid.is_end(_, Vd.Wasm.valid.go(el, _, b), []),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(th, d, b), []), True{}, ht) :
    {Vd.Wasm.valid.if(_ && Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(el, d, b), []),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(el, d, b), []), True{}, he) :
    {Vd.Wasm.valid.if(True{} && _,
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_go_block_empty(
  +c: Vd.Wasm.Ctx, +d: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  hd: {Vd.Wasm.Ctx.label(c, []) == d : Vd.Wasm.Ctx},
  hb: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, Vd.Wasm.Stack{[], False{}, locs}), []) == True{} : Bool}
) -> {Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, body}, rest}, c,
        Vd.Wasm.Stack{vals, poly, locs}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}:
  +b: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, locs}
  %Equal.sym(Vd.Wasm.Ctx, Vd.Wasm.Ctx.label(c, []), d, hd) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(_, Vd.Wasm.valid.go(body, _, b), []),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), []), True{}, hb) :
    {Vd.Wasm.valid.if(_,
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_go_loop_empty(
  +c: Vd.Wasm.Ctx, +d: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  hd: {Vd.Wasm.Ctx.label(c, []) == d : Vd.Wasm.Ctx},
  hb: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, Vd.Wasm.Stack{[], False{}, locs}), []) == True{} : Bool}
) -> {Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, body}, rest}, c,
        Vd.Wasm.Stack{vals, poly, locs}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}:
  +b: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, locs}
  %Equal.sym(Vd.Wasm.Ctx, Vd.Wasm.Ctx.label(c, []), d, hd) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(_, Vd.Wasm.valid.go(body, _, b), []),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), []), True{}, hb) :
    {Vd.Wasm.valid.if(_,
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs})) ==
     Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.ctx_mem_globs(
  ts: List<&2, Sx.Wasm.Functype>, cn: List<&2, U32>, fs: List<&2, U32>,
  tb: List<&2, Sx.Wasm.Tabletype>, lim: Sx.Wasm.Limits, em: List<&2, Sx.Wasm.Memtype>,
  eg: List<&2, Sx.Wasm.Globaltype>, tg: List<&2, U32>, el: List<&2, Sx.Wasm.Valtype>,
  dt: U32, rf: List<&2, U32>, lb: List<&2, List<&2, Sx.Wasm.Valtype>>, rt: List<&2, Sx.Wasm.Valtype>
) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{
    ts, cn, fs, tb,
    Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, lim}, em},
    Con{Sx.Wasm.Globaltype{True{}, RP.i64()}, Con{Sx.Wasm.Globaltype{True{}, RP.i64()}, eg}},
    tg, el, dt, rf, lb, rt
  }

def RP.ctx_mem(
  ts: List<&2, Sx.Wasm.Functype>, cn: List<&2, U32>, fs: List<&2, U32>,
  tb: List<&2, Sx.Wasm.Tabletype>, lim: Sx.Wasm.Limits, em: List<&2, Sx.Wasm.Memtype>,
  gs: List<&2, Sx.Wasm.Globaltype>, tg: List<&2, U32>, el: List<&2, Sx.Wasm.Valtype>,
  dt: U32, rf: List<&2, U32>, lb: List<&2, List<&2, Sx.Wasm.Valtype>>, rt: List<&2, Sx.Wasm.Valtype>
) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{
    ts, cn, fs, tb,
    Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, lim}, em},
    gs, tg, el, dt, rf, lb, rt
  }

# Staged validation of rt_alloc

def RP.rt_alloc_locs() -> List<&2, Vd.Wasm.Local>:
  [
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i32()}
  ]

def RP.rt_alloc_if1_inner_body() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_get{1},
    RP.wrap(),
    Sx.Wasm.Instr.local_get{2},
    RP.wrap(),
    RP.load64(3, 8),
    RP.store64(3, 0),
    Sx.Wasm.Instr.local_get{2},
    Sx.Wasm.Instr.return{}
  ]

def RP.rt_alloc_if1_pre(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{RP.c64n(64),
  Con{Sx.Wasm.Instr.local_get{1},
  Con{RP.c64n(3),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{Sx.Wasm.Instr.local_tee{1},
  Con{RP.wrap(),
  Con{RP.load64(3, 0),
  Con{Sx.Wasm.Instr.local_tee{2},
  Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
  Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
  rest}}}}}}}}}}}

def RP.rt_alloc_if1_body() -> List<&2, Sx.Wasm.Instr>:
  RP.rt_alloc_if1_pre([Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, RP.rt_alloc_if1_inner_body(), []}])

def RP.rt_alloc_if2_pre(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{4},
  Con{Sx.Wasm.Instr.global_get{1},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
  Con{RP.c64n(65535),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{RP.c64n(16),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shr{False{}}},
  Con{RP.wrap(),
  Con{Sx.Wasm.Instr.local_tee{5},
  Con{Sx.Wasm.Instr.memory_grow{0},
  Con{RP.c32(4294967295),
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}},
  rest}}}}}}}}}}}}

def RP.rt_alloc_if2_post() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.global_get{1},
    Sx.Wasm.Instr.local_get{5},
    RP.ext_u(),
    RP.c64n(16),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.global_set{1}
  ]

def RP.rt_alloc_if2_body() -> List<&2, Sx.Wasm.Instr>:
  RP.rt_alloc_if2_pre(Con{
    Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []},
    RP.rt_alloc_if2_post()
  })

def RP.rt_alloc_pre(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{0},
  Con{RP.c64n(1),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.sub{}},
  Con{Sx.Wasm.Instr.local_tee{1},
  Con{RP.c64n(8),
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}},
  rest}}}}}}

def RP.rt_alloc_mid(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{RP.c64n(8),
  Con{Sx.Wasm.Instr.local_get{0},
  Con{RP.c64n(3),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.shl{}},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{Sx.Wasm.Instr.local_set{3},
  Con{Sx.Wasm.Instr.global_get{0},
  Con{Sx.Wasm.Instr.local_tee{2},
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{Sx.Wasm.Instr.local_tee{4},
  Con{Sx.Wasm.Instr.global_get{1},
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.gt{False{}}},
  rest}}}}}}}}}}}}}

def RP.rt_alloc_tail() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_get{4},
    Sx.Wasm.Instr.global_set{0},
    Sx.Wasm.Instr.local_get{2}
  ]

def RP.valid_rt_alloc_if1_pre(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_if1_pre(rest),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc_if1_inner(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.valid.go(RP.rt_alloc_if1_inner_body(),
          RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}),
        []) == True{} : Bool}:
  {==}

def RP.valid_rt_alloc_if1(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.valid.go(RP.rt_alloc_if1_body(),
          RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()])
  +d = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, Con{[], lb}, [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}
  +r1: List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, RP.rt_alloc_if1_inner_body(), []}]
  +e = RP.valid_go_xs(RP.rt_alloc_if1_body(), RP.rt_alloc_if1_pre(r1), c, s0, Some{s0}, {==},
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(RP.rt_alloc_if1_pre(r1), c, s0),
      Vd.Wasm.valid.go(r1, c, s1),
      Some{s0},
      RP.valid_rt_alloc_if1_pre(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, r1),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r1, c, s1),
        Vd.Wasm.valid.go([], c, s0),
        Some{s0},
        RP.valid_go_if_empty(c, d, [], False{}, RP.rt_alloc_locs(), RP.rt_alloc_if1_inner_body(), [], [], {==},
          RP.valid_rt_alloc_if1_inner(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, Con{[], lb}), {==}),
        RP.valid_go_nil(c, s0))))
  RP.is_end_of(c, [], Vd.Wasm.valid.go(RP.rt_alloc_if1_body(), c, s0), s0, e, {==})

def RP.valid_rt_alloc_if2_pre(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_if2_pre(rest),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc_if2_post(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_if2_post(),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Some{Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc_if2(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +lb: List<&2, List<&2, Sx.Wasm.Valtype>>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
        Vd.Wasm.valid.go(RP.rt_alloc_if2_body(),
          RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, [RP.i64()])
  +d = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, Con{[], lb}, [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}
  +r1: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []}, RP.rt_alloc_if2_post()}
  +e = RP.valid_go_xs(RP.rt_alloc_if2_body(), RP.rt_alloc_if2_pre(r1), c, s0, Some{s0}, {==},
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(RP.rt_alloc_if2_pre(r1), c, s0),
      Vd.Wasm.valid.go(r1, c, s1),
      Some{s0},
      RP.valid_rt_alloc_if2_pre(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb, r1),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r1, c, s1),
        Vd.Wasm.valid.go(RP.rt_alloc_if2_post(), c, s0),
        Some{s0},
        RP.valid_go_if_empty(c, d, [], False{}, RP.rt_alloc_locs(), [RP.c64n(0), Sx.Wasm.Instr.return{}], [], RP.rt_alloc_if2_post(), {==}, {==}, {==}),
        RP.valid_rt_alloc_if2_post(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, lb))))
  RP.is_end_of(c, [], Vd.Wasm.valid.go(RP.rt_alloc_if2_body(), c, s0), s0, e, {==})

def RP.valid_rt_alloc_pre(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_pre(rest),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc_mid(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_mid(rest),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc_tail(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.go(RP.rt_alloc_tail(),
        RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}) ==
      Some{Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_alloc_locs()}} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_alloc(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 3, RP.code.rt_alloc()) == True{} : Bool}:
  +ts = List.append(&2, Sx.Wasm.Functype, RP.base_types(), et)
  +fs = List.append(&2, U32, Rt.Rt.type_indices(), ef)
  +eg2: List<&2, Sx.Wasm.Globaltype> = Con{Sx.Wasm.Globaltype{True{}, RP.i64()}, Con{Sx.Wasm.Globaltype{True{}, RP.i32()}, eg}}
  +c = RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf)
  +c1 = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, [[RP.i64()]], [RP.i64()])
  +d1 = RP.ctx_mem_globs(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_alloc_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_alloc_locs()}
  +sf: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_alloc_locs()}
  +r3: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, RP.rt_alloc_if2_body(), []}, RP.rt_alloc_tail()}
  +r2 = RP.rt_alloc_mid(r3)
  +r1: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, RP.rt_alloc_if1_body(), []}, r2}
  +body = RP.rt_alloc_pre(r1)
  +e = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, c1, s0),
    Vd.Wasm.valid.go(r1, c1, s1),
    Some{sf},
    RP.valid_rt_alloc_pre(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, r1),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(r1, c1, s1),
      Vd.Wasm.valid.go(r2, c1, s0),
      Some{sf},
      RP.valid_go_if_empty(c1, d1, [], False{}, RP.rt_alloc_locs(), RP.rt_alloc_if1_body(), [], r2, {==},
        RP.valid_rt_alloc_if1(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, [[], [RP.i64()]]), {==}),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r2, c1, s0),
        Vd.Wasm.valid.go(r3, c1, s1),
        Some{sf},
        RP.valid_rt_alloc_mid(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, r3),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(r3, c1, s1),
          Vd.Wasm.valid.go(RP.rt_alloc_tail(), c1, s0),
          Some{sf},
          RP.valid_go_if_empty(c1, d1, [], False{}, RP.rt_alloc_locs(), RP.rt_alloc_if2_body(), [], RP.rt_alloc_tail(), {==},
            RP.valid_rt_alloc_if2(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf, [[], [RP.i64()]]), {==}),
          RP.valid_rt_alloc_tail(ts, cn, fs, tb, lim, em, eg2, tg, el, dt, rf)))))
  +locs: List<&2, Sx.Wasm.Valtype> = [RP.i64(), RP.i64(), RP.i64(), RP.i64(), RP.i32()]
  RP.valid_code_direct(c, 3, RP.code.rt_alloc(), [RP.i64()], [RP.i64()], locs, body, sf, {==}, {==}, {==},
    RP.valid_go_cast(body, Vd.Wasm.Ctx.func(c, [RP.i64()]), c1,
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals([RP.i64()], True{}), Vd.Wasm.valid.locals(locs, False{}))},
      s0, Some{sf}, {==}, {==}, e),
    {==})

def RP.valid_rt_inc(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 3, RP.code.rt_inc()) == True{} : Bool}:
  {==}

# Compositional CPS validation for pure Bir runtime bodies (validates iterative rt_dec in <0.5s in Lean 4)

def RP.rt_dec_locs() -> List<&2, Vd.Wasm.Local>:
  [
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()}
  ]

def RP.bt_ty(b: Bool) -> Data:
  match b:
    case True{}: Unit
    case False{}: Empty

def RP.ft_abs(-G: Type, h: {False{} == True{} : Bool}) -> G:
  e : Empty = (%Equal.sym(Bool, False{}, True{}, h) : RP.bt_ty(_); Unit{})
  Empty.absurd(G, e)

def RP.and_l(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def RP.and_r(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: RP.ft_abs({b == True{} : Bool}, h)

def RP.local_at_9(r: Nat, hr: {Nat.is_lt(r, 9n) == True{} : Bool}) ->
  {Vd.Wasm.at(Vd.Wasm.Local, RP.rt_dec_locs(), U32.from_nat(r)) == Some{Vd.Wasm.Local{True{}, RP.i64()}} : Maybe<&2, Vd.Wasm.Local>}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+k:
      match k:
        case 0n:
          RP.ft_abs({Vd.Wasm.at(Vd.Wasm.Local, RP.rt_dec_locs(), U32.from_nat(9n)) == Some{Vd.Wasm.Local{True{}, RP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, hr)
        case 1n+j:
          RP.ft_abs({Vd.Wasm.at(Vd.Wasm.Local, RP.rt_dec_locs(), U32.from_nat(10n+j)) == Some{Vd.Wasm.Local{True{}, RP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, hr)

def RP.pure_expr_ok(e: Ir.Bir.Expr) -> Bool:
  match e:
    case Ir.Bir.Expr.const64{_}: True{}
    case Ir.Bir.Expr.get{r}: Nat.is_lt(r, 9n)
    case Ir.Bir.Expr.op{_, a, b}: RP.pure_expr_ok(a) && RP.pure_expr_ok(b)
    case Ir.Bir.Expr.eqz{a}: RP.pure_expr_ok(a)
    case Ir.Bir.Expr.load64{a, _}: RP.pure_expr_ok(a)
    case Ir.Bir.Expr.load32{a, _}: RP.pure_expr_ok(a)
    case _: False{}

def RP.pure_stmt_ok(s: Ir.Bir.Stmt) -> Bool:
  match s:
    case Ir.Bir.Stmt.nop{}: True{}
    case Ir.Bir.Stmt.seq{a, b}: RP.pure_stmt_ok(a) && RP.pure_stmt_ok(b)
    case Ir.Bir.Stmt.set{r, v}: Nat.is_lt(r, 9n) && RP.pure_expr_ok(v)
    case Ir.Bir.Stmt.store64{a, _, v}: RP.pure_expr_ok(a) && RP.pure_expr_ok(v)
    case Ir.Bir.Stmt.store32{a, _, v}: RP.pure_expr_ok(a) && RP.pure_expr_ok(v)
    case Ir.Bir.Stmt.if{cond, y, n}: RP.pure_expr_ok(cond) && RP.pure_stmt_ok(y) && RP.pure_stmt_ok(n)
    case Ir.Bir.Stmt.while{cond, b}: RP.pure_expr_ok(cond) && RP.pure_stmt_ok(b)
    case _: False{}

def RP.u32_from_64() -> {U32.from_nat(64n) == 64 : U32}:
  {==}

def RP.u32_from_32() -> {U32.from_nat(32n) == 32 : U32}:
  {==}

def RP.is_align_3_64() -> {Vd.Wasm.valid.is_align(3, 64n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(64n), 64, RP.u32_from_64()) :
    {U32.is_le(3, U32.from_nat(Nat.sub(U32.log2(_), 3n))) == True{} : Bool}
  {==}

def RP.is_align_2_32() -> {Vd.Wasm.valid.is_align(2, 32n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(32n), 32, RP.u32_from_32()) :
    {U32.is_le(2, U32.from_nat(Nat.sub(U32.log2(_), 3n))) == True{} : Bool}
  {==}

def RP.word_cmp_pad_lt(n: Nat, +m: Nat, w: Word(n), +hi: Word(m),
  h: {Word.cmp(m, Word.zero(m), hi) == LT{} : Cmp}
) -> {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, w), Sd.Word.cat(n, m, Word.zero(n), hi)) == LT{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          h
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          %Equal.sym(Cmp,
            Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, Word.zero(p), hi)),
            LT{}, RP.word_cmp_pad_lt(p, m, t, hi, h)) :
            {Word.cmp.fin(a, False{}, _) == LT{} : Cmp}
          {==}

def RP.offset_u32_ok(off: U32) ->
  {Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, Em.Emit.u32_to_w64(off)) == True{} : Bool}:
  match off:
    case U32{+w}:
      %Equal.sym(Cmp,
        Word.cmp(64n, Sd.Word.pad(32n, 32n, w), Sd.Word.cat(32n, 32n, Word.zero(32n), Vd.Wasm.valid.bit(32n, 0n))),
        LT{}, RP.word_cmp_pad_lt(32n, 32n, w, Vd.Wasm.valid.bit(32n, 0n), {==})) :
        {Cmp.is_lt(_) == True{} : Bool}
      {==}

def RP.memop_of_some(
  +at: Sx.Wasm.Addrtype, +al: U32, +off: Word(64n), +n: Nat, f: Sx.Wasm.Valtype -> Sx.Wasm.Functype,
  h1: {Vd.Wasm.valid.is_align(al, n) == True{} : Bool},
  h2: {Vd.Wasm.valid.is_offset(at, off) == True{} : Bool}
) -> {Vd.Wasm.valid.memop.of(Some{at}, al, off, n, f) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_align(al, n), True{}, h1) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, _ && Vd.Wasm.valid.is_offset(at, off), f(Vd.Wasm.valid.addr(at))) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_offset(at, off), True{}, h2) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, True{} && _, f(Vd.Wasm.valid.addr(at))) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

def RP.mem_label(
  c: Vd.Wasm.Ctx, +lb: List<&2, Sx.Wasm.Valtype>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.mem(Vd.Wasm.Ctx.label(c, lb), 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      hmem

def RP.valid_load64_step(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +rest: List<&2, Sx.Wasm.Instr>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go(
        Con{RP.wrap(), Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, rest}},
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
  +si: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i32()}, vals}, False{}, RP.rt_dec_locs()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
       Vd.Wasm.valid.apply(c,
         Vd.Wasm.valid.memop.of(_, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [RP.i64()]}), si),
       e2 => Vd.Wasm.valid.go(rest, c, e2)) == Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [RP.i64()]}),
    Some{Sx.Wasm.Functype{[RP.i32()], [RP.i64()]}},
    RP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [RP.i64()]},
      RP.is_align_3_64(), RP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, si), e2 => Vd.Wasm.valid.go(rest, c, e2)) ==
     Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_load32_step(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +rest: List<&2, Sx.Wasm.Instr>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go(
        Con{RP.wrap(), Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, rest}},
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
  +si: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i32()}, vals}, False{}, RP.rt_dec_locs()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
       Vd.Wasm.valid.apply(c,
         Vd.Wasm.valid.memop.of(_, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [RP.i64()]}), si),
       e2 => Vd.Wasm.valid.go(rest, c, e2)) == Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [RP.i64()]}),
    Some{Sx.Wasm.Functype{[RP.i32()], [RP.i64()]}},
    RP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [RP.i64()]},
      RP.is_align_2_32(), RP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, si), e2 => Vd.Wasm.valid.go(rest, c, e2)) ==
     Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_store64_step(
  +c: Vd.Wasm.Ctx, +off: U32, +rest: List<&2, Sx.Wasm.Instr>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go(
        Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}, rest},
        c, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s2: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
       Vd.Wasm.valid.apply(c,
         Vd.Wasm.valid.memop.of(_, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, RP.i64()], []}), s2),
       e2 => Vd.Wasm.valid.go(rest, c, e2)) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, RP.i64()], []}),
    Some{Sx.Wasm.Functype{[RP.i32(), RP.i64()], []}},
    RP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, RP.i64()], []},
      RP.is_align_3_64(), RP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s2), e2 => Vd.Wasm.valid.go(rest, c, e2)) ==
     Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_store32_step(
  +c: Vd.Wasm.Ctx, +off: U32, +rest: List<&2, Sx.Wasm.Instr>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go(
        Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}, rest},
        c, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s2: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
       Vd.Wasm.valid.apply(c,
         Vd.Wasm.valid.memop.of(_, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, RP.i64()], []}), s2),
       e2 => Vd.Wasm.valid.go(rest, c, e2)) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, RP.i64()], []}),
    Some{Sx.Wasm.Functype{[RP.i32(), RP.i64()], []}},
    RP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, RP.i64()], []},
      RP.is_align_2_32(), RP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s2), e2 => Vd.Wasm.valid.go(rest, c, e2)) ==
     Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def RP.valid_bir_op_cps(
  +c: Vd.Wasm.Ctx, op: Ir.Bir.Op, +vals: List<&2, Vd.Wasm.Operand>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_op(op), rest), c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, Con{Vd.Wasm.Operand.val{RP.i64()}, vals}}, False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  match op:
    case Ir.Bir.Op.add{}: {==}
    case Ir.Bir.Op.sub{}: {==}
    case Ir.Bir.Op.mul{}: {==}
    case Ir.Bir.Op.and{}: {==}
    case Ir.Bir.Op.or{}: {==}
    case Ir.Bir.Op.xor{}: {==}
    case Ir.Bir.Op.shl{}: {==}
    case Ir.Bir.Op.shr_u{}: {==}
    case Ir.Bir.Op.eq{}: {==}
    case Ir.Bir.Op.ne{}: {==}
    case Ir.Bir.Op.lt_u{}: {==}
    case Ir.Bir.Op.le_u{}: {==}
    case Ir.Bir.Op.gt_u{}: {==}
    case Ir.Bir.Op.ge_u{}: {==}

def RP.valid_bir_expr_cps(
  e: Ir.Bir.Expr, +c: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  +hok: {RP.pure_expr_ok(e) == True{} : Bool}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(e), rest), c,
        Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{+r}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, RP.rt_dec_locs(), U32.from_nat(r)),
        Some{Vd.Wasm.Local{True{}, RP.i64()}}, RP.local_at_9(r, hok)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
          Vd.Wasm.valid.local_get.of(_, s0),
          e2 => Vd.Wasm.valid.go(rest, c, e2)) == Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      +s2: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, Con{Vd.Wasm.Operand.val{RP.i64()}, vals}}, False{}, RP.rt_dec_locs()}
      +r_op = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_op(op), rest)
      +r_b = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(b), r_op)
      +ha = RP.and_l(RP.pure_expr_ok(a), RP.pure_expr_ok(b), hok)
      +hb = RP.and_r(RP.pure_expr_ok(a), RP.pure_expr_ok(b), hok)
      +e1 = WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op)), rest)
      +e2 = Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>, x => List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), x),
              List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op)), rest), r_b,
              WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op), rest))
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_b), c, s0, Vd.Wasm.valid.go(rest, c, s1),
        Equal.trans(List<&2, Sx.Wasm.Instr>,
          List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op))), rest),
          List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op)), rest)),
          List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_b), e1, e2),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_b), c, s0),
          Vd.Wasm.valid.go(r_b, c, s1),
          Vd.Wasm.valid.go(rest, c, s1),
          RP.valid_bir_expr_cps(a, c, vals, r_b, hmem, ha),
          Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
            Vd.Wasm.valid.go(r_b, c, s1),
            Vd.Wasm.valid.go(r_op, c, s2),
            Vd.Wasm.valid.go(rest, c, s1),
            RP.valid_bir_expr_cps(b, c, Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, r_op, hmem, hb),
            RP.valid_bir_op_cps(c, op, vals, rest))))
    case Ir.Bir.Expr.eqz{+a}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      +tail: List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}]
      +r_tail = List.append(&2, Sx.Wasm.Instr, tail, rest)
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), tail), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_tail), c, s0, Vd.Wasm.valid.go(rest, c, s1),
        WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), tail, rest),
        RP.valid_bir_expr_cps(a, c, vals, r_tail, hmem, hok))
    case Ir.Bir.Expr.load64{+a, +off}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      +li: Sx.Wasm.Instr = Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}
      +tail: List<&2, Sx.Wasm.Instr> = [RP.wrap(), li]
      +r_tail: List<&2, Sx.Wasm.Instr> = Con{RP.wrap(), Con{li, rest}}
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), tail), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_tail), c, s0, Vd.Wasm.valid.go(rest, c, s1),
        WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), tail, rest),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_tail), c, s0),
          Vd.Wasm.valid.go(r_tail, c, s1),
          Vd.Wasm.valid.go(rest, c, s1),
          RP.valid_bir_expr_cps(a, c, vals, r_tail, hmem, hok),
          RP.valid_load64_step(c, off, vals, rest, hmem)))
    case Ir.Bir.Expr.load32{+a, +off}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      +li: Sx.Wasm.Instr = Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}
      +tail: List<&2, Sx.Wasm.Instr> = [RP.wrap(), li]
      +r_tail: List<&2, Sx.Wasm.Instr> = Con{RP.wrap(), Con{li, rest}}
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), tail), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_tail), c, s0, Vd.Wasm.valid.go(rest, c, s1),
        WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), tail, rest),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_tail), c, s0),
          Vd.Wasm.valid.go(r_tail, c, s1),
          Vd.Wasm.valid.go(rest, c, s1),
          RP.valid_bir_expr_cps(a, c, vals, r_tail, hmem, hok),
          RP.valid_load32_step(c, off, vals, rest, hmem)))
    case Ir.Bir.Expr.simd_eq{+a, +b, +l}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(Ir.Bir.Expr.simd_eq{a, b, l}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Expr.hash64{+a, +l}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{vals, False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(Ir.Bir.Expr.hash64{a, l}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s1) : Maybe<&2, Vd.Wasm.Stack>}, hok)

def RP.valid_local_set_9(
  +c: Vd.Wasm.Ctx, r: Nat, +rest: List<&2, Sx.Wasm.Instr>,
  hr: {Nat.is_lt(r, 9n) == True{} : Bool}
) -> {Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.local_set{U32.from_nat(r)}, rest}, c,
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+k:
      match k:
        case 0n:
          RP.ft_abs({Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.local_set{U32.from_nat(9n)}, rest}, c,
            Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}) ==
          Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}, hr)
        case 1n+j:
          RP.ft_abs({Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.local_set{U32.from_nat(10n+j)}, rest}, c,
            Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}) ==
          Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}, hr)

def RP.valid_stmt_store64_case(
  +c: Vd.Wasm.Ctx, +a: Ir.Bir.Expr, +off: U32, +v: Ir.Bir.Expr, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  ha: {RP.pure_expr_ok(a) == True{} : Bool},
  hv: {RP.pure_expr_ok(v) == True{} : Bool}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.store64{a, off, v}), rest), c,
        Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
  +s2: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}
  +si: Sx.Wasm.Instr = Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}
  +st: List<&2, Sx.Wasm.Instr> = [si]
  +r_st: List<&2, Sx.Wasm.Instr> = Con{si, rest}
  +r_v = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(v), r_st)
  +r_w: List<&2, Sx.Wasm.Instr> = Con{RP.wrap(), r_v}
  +e1 = WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}, rest)
  +e2 = Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          x => List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), x}),
          List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(v), st), rest), r_v,
          WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(v), st, rest))
  RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}), rest),
    List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), c, s0, Vd.Wasm.valid.go(rest, c, s0),
    Equal.trans(List<&2, Sx.Wasm.Instr>,
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}), rest),
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(v), st), rest)}),
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), e1, e2),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), c, s0),
      Vd.Wasm.valid.go(r_w, c, s1),
      Vd.Wasm.valid.go(rest, c, s0),
      RP.valid_bir_expr_cps(a, c, [], r_w, hmem, ha),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r_w, c, s1),
        Vd.Wasm.valid.go(r_st, c, s2),
        Vd.Wasm.valid.go(rest, c, s0),
        RP.valid_bir_expr_cps(v, c, [Vd.Wasm.Operand.val{RP.i32()}], r_st, hmem, hv),
        RP.valid_store64_step(c, off, rest, hmem))))

def RP.valid_stmt_store32_case(
  +c: Vd.Wasm.Ctx, +a: Ir.Bir.Expr, +off: U32, +v: Ir.Bir.Expr, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  ha: {RP.pure_expr_ok(a) == True{} : Bool},
  hv: {RP.pure_expr_ok(v) == True{} : Bool}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.store32{a, off, v}), rest), c,
        Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
  +s2: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}, Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_dec_locs()}
  +si: Sx.Wasm.Instr = Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}
  +st: List<&2, Sx.Wasm.Instr> = [si]
  +r_st: List<&2, Sx.Wasm.Instr> = Con{si, rest}
  +r_v = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(v), r_st)
  +r_w: List<&2, Sx.Wasm.Instr> = Con{RP.wrap(), r_v}
  +e1 = WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}, rest)
  +e2 = Equal.cong(List<&2, Sx.Wasm.Instr>, List<&2, Sx.Wasm.Instr>,
          x => List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), x}),
          List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(v), st), rest), r_v,
          WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(v), st, rest))
  RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}), rest),
    List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), c, s0, Vd.Wasm.valid.go(rest, c, s0),
    Equal.trans(List<&2, Sx.Wasm.Instr>,
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(a), Con{RP.wrap(), WEP.WEP.ic(WEP.WEP.spec_expr(v), st)}), rest),
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), Con{RP.wrap(), List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(v), st), rest)}),
      List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), e1, e2),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(a), r_w), c, s0),
      Vd.Wasm.valid.go(r_w, c, s1),
      Vd.Wasm.valid.go(rest, c, s0),
      RP.valid_bir_expr_cps(a, c, [], r_w, hmem, ha),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r_w, c, s1),
        Vd.Wasm.valid.go(r_st, c, s2),
        Vd.Wasm.valid.go(rest, c, s0),
        RP.valid_bir_expr_cps(v, c, [Vd.Wasm.Operand.val{RP.i32()}], r_st, hmem, hv),
        RP.valid_store32_step(c, off, rest, hmem))))

def RP.valid_stmt_if_case(
  +c: Vd.Wasm.Ctx, +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  hc: {RP.pure_expr_ok(cond) == True{} : Bool},
  hy: {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(yes), []), Vd.Wasm.Ctx.label(c, []),
         Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
       Some{Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}} : Maybe<&2, Vd.Wasm.Stack>},
  hn: {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(no), []), Vd.Wasm.Ctx.label(c, []),
         Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
       Some{Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}} : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.if{cond, yes, no}), rest), c,
        Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
  +d = Vd.Wasm.Ctx.label(c, [])
  +th = WEP.WEP.spec_stmt(yes)
  +el_s = WEP.WEP.spec_stmt(no)
  +if_i: Sx.Wasm.Instr = Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, th, el_s}
  +r_w: List<&2, Sx.Wasm.Instr> = Con{RP.wrap(), Con{if_i, rest}}
  +hty: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(th, d, s0), []) == True{} : Bool} =
    RP.is_end_of(d, [], Vd.Wasm.valid.go(th, d, s0), s0,
      RP.valid_go_xs(th, List.append(&2, Sx.Wasm.Instr, th, []), d, s0, Some{s0},
        Equal.sym(List<&2, Sx.Wasm.Instr>, List.append(&2, Sx.Wasm.Instr, th, []), th, RP.app_nil_r(Sx.Wasm.Instr, th)), hy),
      {==})
  +hel: {Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(el_s, d, s0), []) == True{} : Bool} =
    RP.is_end_of(d, [], Vd.Wasm.valid.go(el_s, d, s0), s0,
      RP.valid_go_xs(el_s, List.append(&2, Sx.Wasm.Instr, el_s, []), d, s0, Some{s0},
        Equal.sym(List<&2, Sx.Wasm.Instr>, List.append(&2, Sx.Wasm.Instr, el_s, []), el_s, RP.app_nil_r(Sx.Wasm.Instr, el_s)), hn),
      {==})
  RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(cond), [RP.wrap(), if_i]), rest),
    List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), r_w), c, s0, Vd.Wasm.valid.go(rest, c, s0),
    WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), [RP.wrap(), if_i], rest),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), r_w), c, s0),
      Vd.Wasm.valid.go(r_w, c, s1),
      Vd.Wasm.valid.go(rest, c, s0),
      RP.valid_bir_expr_cps(cond, c, [], r_w, hmem, hc),
      RP.valid_go_if_empty(c, d, [], False{}, RP.rt_dec_locs(), th, el_s, rest, {==}, hty, hel)))

def RP.valid_go_br0_c2(
  c: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.br{0}], Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{vals, poly, locs}) ==
      Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def RP.valid_go_eqz_brif1_c2(
  c: Vd.Wasm.Ctx, +rest: List<&2, Sx.Wasm.Instr>, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.go(Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1}, rest}},
        Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []),
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{RP.i64()}, vals}, poly, locs}) ==
      Vd.Wasm.valid.go(rest,
        Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []),
        Vd.Wasm.Stack{vals, poly, locs}) : Maybe<&2, Vd.Wasm.Stack>}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def RP.valid_stmt_while_case(
  +c: Vd.Wasm.Ctx, +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  hc: {RP.pure_expr_ok(cond) == True{} : Bool},
  hb: {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.br{0}]),
         Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
       Vd.Wasm.valid.go([Sx.Wasm.Instr.br{0}],
         Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.while{cond, body}), rest), c,
        Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
  +c1 = Vd.Wasm.Ctx.label(c, [])
  +c2 = Vd.Wasm.Ctx.label(c1, [])
  +sf: Vd.Wasm.Stack = Vd.Wasm.Stack{[], True{}, RP.rt_dec_locs()}
  +r_br = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.br{0}])
  +r_chk: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1}, r_br}}
  +loop_body = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(cond), r_chk)
  +hbr0: {Vd.Wasm.valid.go([Sx.Wasm.Instr.br{0}], c2, s0) == Some{sf} : Maybe<&2, Vd.Wasm.Stack>} =
    RP.valid_go_br0_c2(c, [], False{}, RP.rt_dec_locs())
  +hlb_go: {Vd.Wasm.valid.go(loop_body, c2, s0) == Some{sf} : Maybe<&2, Vd.Wasm.Stack>} =
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(loop_body, c2, s0),
      Vd.Wasm.valid.go(r_chk, c2, s1),
      Some{sf},
      RP.valid_bir_expr_cps(cond, c2, [], r_chk, RP.mem_label(c1, [], RP.mem_label(c, [], hmem)), hc),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r_chk, c2, s1),
        Vd.Wasm.valid.go(r_br, c2, s0),
        Some{sf},
        RP.valid_go_eqz_brif1_c2(c, r_br, [], False{}, RP.rt_dec_locs()),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(r_br, c2, s0),
          Vd.Wasm.valid.go([Sx.Wasm.Instr.br{0}], c2, s0),
          Some{sf}, hb, hbr0)))
  +hlb: {Vd.Wasm.valid.is_end(c2, Vd.Wasm.valid.go(loop_body, c2, s0), []) == True{} : Bool} =
    RP.is_end_of(c2, [], Vd.Wasm.valid.go(loop_body, c2, s0), sf, hlb_go, {==})
  +hloop: {Vd.Wasm.valid.is_end(c1, Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, loop_body}], c1, s0), []) == True{} : Bool} =
    RP.is_end_of(c1, [], Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, loop_body}], c1, s0), s0,
      RP.valid_go_loop_empty(c1, c2, [], False{}, RP.rt_dec_locs(), loop_body, [], {==}, hlb),
      {==})
  RP.valid_go_block_empty(c, c1, [], False{}, RP.rt_dec_locs(), [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, loop_body}], rest, {==}, hloop)

def RP.valid_bir_stmt_cps(
  s: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +rest: List<&2, Sx.Wasm.Instr>,
  +hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>},
  +hok: {RP.pure_stmt_ok(s) == True{} : Bool}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(s), rest), c,
        Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) ==
      Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  match s:
    case Ir.Bir.Stmt.nop{}:
      {==}
    case Ir.Bir.Stmt.seq{+a, +b}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      +ha = RP.and_l(RP.pure_stmt_ok(a), RP.pure_stmt_ok(b), hok)
      +hb = RP.and_r(RP.pure_stmt_ok(a), RP.pure_stmt_ok(b), hok)
      +rb = List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(b), rest)
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b)), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(a), rb), c, s0, Vd.Wasm.valid.go(rest, c, s0),
        WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_stmt(a), WEP.WEP.spec_stmt(b), rest),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(a), rb), c, s0),
          Vd.Wasm.valid.go(rb, c, s0),
          Vd.Wasm.valid.go(rest, c, s0),
          RP.valid_bir_stmt_cps(a, c, rb, hmem, ha),
          RP.valid_bir_stmt_cps(b, c, rest, hmem, hb)))
    case Ir.Bir.Stmt.set{+r, +v}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
      +hr = RP.and_l(Nat.is_lt(r, 9n), RP.pure_expr_ok(v), hok)
      +hv = RP.and_r(Nat.is_lt(r, 9n), RP.pure_expr_ok(v), hok)
      +tail: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.local_set{U32.from_nat(r)}, rest}
      RP.valid_go_xs(List.append(&2, Sx.Wasm.Instr, WEP.WEP.ic(WEP.WEP.spec_expr(v), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}]), rest),
        List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(v), tail), c, s0, Vd.Wasm.valid.go(rest, c, s0),
        WEP.WEP.app_assoc(Sx.Wasm.Instr, WEP.WEP.spec_expr(v), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}], rest),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_expr(v), tail), c, s0),
          Vd.Wasm.valid.go(tail, c, s1),
          Vd.Wasm.valid.go(rest, c, s0),
          RP.valid_bir_expr_cps(v, c, [], tail, hmem, hv),
          RP.valid_local_set_9(c, r, rest, hr)))
    case Ir.Bir.Stmt.store64{+a, +off, +v}:
      RP.valid_stmt_store64_case(c, a, off, v, rest, hmem,
        RP.and_l(RP.pure_expr_ok(a), RP.pure_expr_ok(v), hok),
        RP.and_r(RP.pure_expr_ok(a), RP.pure_expr_ok(v), hok))
    case Ir.Bir.Stmt.store32{+a, +off, +v}:
      RP.valid_stmt_store32_case(c, a, off, v, rest, hmem,
        RP.and_l(RP.pure_expr_ok(a), RP.pure_expr_ok(v), hok),
        RP.and_r(RP.pure_expr_ok(a), RP.pure_expr_ok(v), hok))
    case Ir.Bir.Stmt.if{+cond, +yes, +no}:
      +hcy = RP.and_l(RP.pure_expr_ok(cond) && RP.pure_stmt_ok(yes), RP.pure_stmt_ok(no), hok)
      +hn = RP.and_r(RP.pure_expr_ok(cond) && RP.pure_stmt_ok(yes), RP.pure_stmt_ok(no), hok)
      +hc = RP.and_l(RP.pure_expr_ok(cond), RP.pure_stmt_ok(yes), hcy)
      +hy = RP.and_r(RP.pure_expr_ok(cond), RP.pure_stmt_ok(yes), hcy)
      +hm1 = RP.mem_label(c, [], hmem)
      RP.valid_stmt_if_case(c, cond, yes, no, rest, hmem, hc,
        RP.valid_bir_stmt_cps(yes, Vd.Wasm.Ctx.label(c, []), [], hm1, hy),
        RP.valid_bir_stmt_cps(no, Vd.Wasm.Ctx.label(c, []), [], hm1, hn))
    case Ir.Bir.Stmt.while{+cond, +body}:
      +hc = RP.and_l(RP.pure_expr_ok(cond), RP.pure_stmt_ok(body), hok)
      +hb = RP.and_r(RP.pure_expr_ok(cond), RP.pure_stmt_ok(body), hok)
      +c1 = Vd.Wasm.Ctx.label(c, [])
      +hm2 = RP.mem_label(c1, [], RP.mem_label(c, [], hmem))
      RP.valid_stmt_while_case(c, cond, body, rest, hmem, hc,
        RP.valid_bir_stmt_cps(body, Vd.Wasm.Ctx.label(c1, []), [Sx.Wasm.Instr.br{0}], hm2, hb))
    case Ir.Bir.Stmt.mem_copy{+a, +b, +l}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.mem_copy{a, b, l}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.switch{+scr, +arms, +dflt, +n}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.switch{scr, arms, dflt, n}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.arm{+tg2, +bd, +nxt}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.arm{tg2, bd, nxt}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.call{+dst, +f, +args}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.call{dst, f, args}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.call_ref{+dst, +ti, +args, +fn}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.call_ref{dst, ti, args, fn}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.ret{+v}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.ret{v}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)
    case Ir.Bir.Stmt.halt{+v}:
      +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
      RP.ft_abs({Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, WEP.WEP.spec_stmt(Ir.Bir.Stmt.halt{v}), rest), c, s0) == Vd.Wasm.valid.go(rest, c, s0) : Maybe<&2, Vd.Wasm.Stack>}, hok)

def RP.rt_dec_body_ok() -> {RP.pure_stmt_ok(Rt.Rt.bir.rt_dec_body()) == True{} : Bool}:
  {==}

def RP.valid_rt_dec_of(
  +body_s: Ir.Bir.Stmt,
  hok: {RP.pure_stmt_ok(body_s) == True{} : Bool},
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 3, WEP.WEP.spec_func_code(8n, body_s)) == True{} : Bool}:
  +ts = List.append(&2, Sx.Wasm.Functype, RP.base_types(), et)
  +fs = List.append(&2, U32, Rt.Rt.type_indices(), ef)
  +gs = List.append(&2, Sx.Wasm.Globaltype, RP.base_globals(), eg)
  +c = RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf)
  +c1 = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_dec_locs()}
  +sf: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_dec_locs()}
  +body = WEP.WEP.ic(WEP.WEP.spec_stmt(body_s), [RP.c64n(0)])
  +e = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, c1, s0),
    Vd.Wasm.valid.go([RP.c64n(0)], c1, s0),
    Some{sf},
    RP.valid_bir_stmt_cps(body_s, c1, [RP.c64n(0)], {==}, hok),
    RP.valid_go_c64n(c1, [], False{}, RP.rt_dec_locs(), 0))
  +locs = WEP.WEP.spec_locals(8n)
  RP.valid_code_direct(c, 3, WEP.WEP.spec_func_code(8n, body_s), [RP.i64()], [RP.i64()], locs, body, sf, {==}, {==}, {==},
    RP.valid_go_cast(body, Vd.Wasm.Ctx.func(c, [RP.i64()]), c1,
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals([RP.i64()], True{}), Vd.Wasm.valid.locals(locs, False{}))},
      s0, Some{sf}, {==}, {==}, e),
    {==})

def RP.code_rt_dec_eq() -> {RP.code.rt_dec() == WEP.WEP.spec_func_code(8n, Rt.Rt.bir.rt_dec_body()) : Dc.Wasm.Code}:
  {==}

def RP.valid_rt_dec(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 3, RP.code.rt_dec()) == True{} : Bool}:
  %Equal.sym(Dc.Wasm.Code, RP.code.rt_dec(), WEP.WEP.spec_func_code(8n, Rt.Rt.bir.rt_dec_body()), RP.code_rt_dec_eq()) :
    {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 3, _) == True{} : Bool}
  RP.valid_rt_dec_of(Rt.Rt.bir.rt_dec_body(), RP.rt_dec_body_ok(), et, cn, ef, tb, lim, em, eg, tg, el, dt, rf)

def RP.valid_rt_reuse_fb(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 4, RP.code.rt_reuse_fb()) == True{} : Bool}:
  {==}

# Staged validation of rt_v128_eq

def RP.rt_v128_eq_locs() -> List<&2, Vd.Wasm.Local>:
  [
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()},
    Vd.Wasm.Local{True{}, RP.i64()}
  ]

def RP.rt_v128_eq_l1_p1(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.local_get{4},
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
  Con{Sx.Wasm.Instr.br_if{1},
  Con{Sx.Wasm.Instr.local_get{0},
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{RP.wrap(),
  Con{RP.vload0(),
  rest}}}}}}}}}

def RP.rt_v128_eq_l1_p2(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{1},
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{RP.wrap(),
  Con{RP.vload0(),
  Con{Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.relop{Dc.Wasm.i8x16(), Sx.Wasm.Relop.eq{}}},
  Con{Sx.Wasm.Instr.vec{Sx.Wasm.Vecop.all_true{Dc.Wasm.i8x16()}},
  Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}},
  rest}}}}}}}}

def RP.rt_v128_eq_l1_p3() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_get{3},
    RP.c64n(16),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_set{3},
    Sx.Wasm.Instr.br{0}
  ]

def RP.rt_v128_eq_l1_body() -> List<&2, Sx.Wasm.Instr>:
  RP.rt_v128_eq_l1_p1(RP.rt_v128_eq_l1_p2(Con{
    Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []},
    RP.rt_v128_eq_l1_p3()
  }))

def RP.rt_v128_eq_l2_p1(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.local_get{2},
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.ge{False{}}},
  Con{Sx.Wasm.Instr.br_if{1},
  Con{Sx.Wasm.Instr.local_get{0},
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{RP.wrap(),
  Con{RP.load8u(),
  rest}}}}}}}}}

def RP.rt_v128_eq_l2_p2(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{1},
  Con{Sx.Wasm.Instr.local_get{3},
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
  Con{RP.wrap(),
  Con{RP.load8u(),
  Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}},
  rest}}}}}}

def RP.rt_v128_eq_l2_p3() -> List<&2, Sx.Wasm.Instr>:
  [
    Sx.Wasm.Instr.local_get{3},
    RP.c64n(1),
    Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.add{}},
    Sx.Wasm.Instr.local_set{3},
    Sx.Wasm.Instr.br{0}
  ]

def RP.rt_v128_eq_l2_body() -> List<&2, Sx.Wasm.Instr>:
  RP.rt_v128_eq_l2_p1(RP.rt_v128_eq_l2_p2(Con{
    Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []},
    RP.rt_v128_eq_l2_p3()
  }))

def RP.rt_v128_eq_pre(rest: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  Con{Sx.Wasm.Instr.local_get{2},
  Con{RP.c64(4294967280, 4294967295),
  Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}},
  Con{Sx.Wasm.Instr.local_set{4},
  rest}}}}

def RP.valid_rt_v128_eq_l1_p1(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l1_p1(rest),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{Sx.Wasm.Valtype.v128{}}], False{}, RP.rt_v128_eq_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l1_p2(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l1_p2(rest),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{Sx.Wasm.Valtype.v128{}}], False{}, RP.rt_v128_eq_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l1_p3(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l1_p3(),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) ==
      Some{Vd.Wasm.Stack{[], True{}, RP.rt_v128_eq_locs()}} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l1(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.valid.go(RP.rt_v128_eq_l1_body(),
          RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()])
  +d = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}
  +sv: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{Sx.Wasm.Valtype.v128{}}], False{}, RP.rt_v128_eq_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}
  +sp: Vd.Wasm.Stack = Vd.Wasm.Stack{[], True{}, RP.rt_v128_eq_locs()}
  +r2: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []}, RP.rt_v128_eq_l1_p3()}
  +r1 = RP.rt_v128_eq_l1_p2(r2)
  +e = RP.valid_go_xs(RP.rt_v128_eq_l1_body(), RP.rt_v128_eq_l1_p1(r1), c, s0, Some{sp}, {==},
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(RP.rt_v128_eq_l1_p1(r1), c, s0),
      Vd.Wasm.valid.go(r1, c, sv),
      Some{sp},
      RP.valid_rt_v128_eq_l1_p1(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, r1),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r1, c, sv),
        Vd.Wasm.valid.go(r2, c, s1),
        Some{sp},
        RP.valid_rt_v128_eq_l1_p2(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, r2),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(r2, c, s1),
          Vd.Wasm.valid.go(RP.rt_v128_eq_l1_p3(), c, s0),
          Some{sp},
          RP.valid_go_if_empty(c, d, [], False{}, RP.rt_v128_eq_locs(), [RP.c64n(0), Sx.Wasm.Instr.return{}], [], RP.rt_v128_eq_l1_p3(), {==}, {==}, {==}),
          RP.valid_rt_v128_eq_l1_p3(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)))))
  RP.is_end_of(c, [], Vd.Wasm.valid.go(RP.rt_v128_eq_l1_body(), c, s0), sp, e, {==})

def RP.valid_rt_v128_eq_b1(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l1_body()}],
          RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()])
  +d = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}
  +e = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l1_body()}], c, s0),
    Vd.Wasm.valid.go([], c, s0),
    Some{s0},
    RP.valid_go_loop_empty(c, d, [], False{}, RP.rt_v128_eq_locs(), RP.rt_v128_eq_l1_body(), [], {==},
      RP.valid_rt_v128_eq_l1(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)),
    RP.valid_go_nil(c, s0))
  RP.is_end_of(c, [], Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l1_body()}], c, s0), s0, e, {==})

def RP.valid_rt_v128_eq_l2_p1(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l2_p1(rest),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l2_p2(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l2_p2(rest),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l2_p3(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_l2_p3(),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) ==
      Some{Vd.Wasm.Stack{[], True{}, RP.rt_v128_eq_locs()}} : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq_l2(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.valid.go(RP.rt_v128_eq_l2_body(),
          RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()])
  +d = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}
  +s1: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i32()}], False{}, RP.rt_v128_eq_locs()}
  +sp: Vd.Wasm.Stack = Vd.Wasm.Stack{[], True{}, RP.rt_v128_eq_locs()}
  +r2: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, [RP.c64n(0), Sx.Wasm.Instr.return{}], []}, RP.rt_v128_eq_l2_p3()}
  +r1 = RP.rt_v128_eq_l2_p2(r2)
  +e = RP.valid_go_xs(RP.rt_v128_eq_l2_body(), RP.rt_v128_eq_l2_p1(r1), c, s0, Some{sp}, {==},
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(RP.rt_v128_eq_l2_p1(r1), c, s0),
      Vd.Wasm.valid.go(r1, c, s1),
      Some{sp},
      RP.valid_rt_v128_eq_l2_p1(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, r1),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r1, c, s1),
        Vd.Wasm.valid.go(r2, c, s1),
        Some{sp},
        RP.valid_rt_v128_eq_l2_p2(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, r2),
        Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
          Vd.Wasm.valid.go(r2, c, s1),
          Vd.Wasm.valid.go(RP.rt_v128_eq_l2_p3(), c, s0),
          Some{sp},
          RP.valid_go_if_empty(c, d, [], False{}, RP.rt_v128_eq_locs(), [RP.c64n(0), Sx.Wasm.Instr.return{}], [], RP.rt_v128_eq_l2_p3(), {==}, {==}, {==}),
          RP.valid_rt_v128_eq_l2_p3(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)))))
  RP.is_end_of(c, [], Vd.Wasm.valid.go(RP.rt_v128_eq_l2_body(), c, s0), sp, e, {==})

def RP.valid_rt_v128_eq_b2(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.is_end(
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()]),
        Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l2_body()}],
          RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()]),
          Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}),
        []) == True{} : Bool}:
  +c = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()])
  +d = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}
  +e = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l2_body()}], c, s0),
    Vd.Wasm.valid.go([], c, s0),
    Some{s0},
    RP.valid_go_loop_empty(c, d, [], False{}, RP.rt_v128_eq_locs(), RP.rt_v128_eq_l2_body(), [], {==},
      RP.valid_rt_v128_eq_l2(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)),
    RP.valid_go_nil(c, s0))
  RP.is_end_of(c, [], Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l2_body()}], c, s0), s0, e, {==})

def RP.valid_rt_v128_eq_pre(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +fs: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>, +rest: List<&2, Sx.Wasm.Instr>
) -> {Vd.Wasm.valid.go(RP.rt_v128_eq_pre(rest),
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) ==
      Vd.Wasm.valid.go(rest,
        RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[RP.i64()]], [RP.i64()]),
        Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}) : Maybe<&2, Vd.Wasm.Stack>}:
  {==}

def RP.valid_rt_v128_eq(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 5, RP.code.rt_v128_eq()) == True{} : Bool}:
  +ts = List.append(&2, Sx.Wasm.Functype, RP.base_types(), et)
  +fs = List.append(&2, U32, Rt.Rt.type_indices(), ef)
  +gs = List.append(&2, Sx.Wasm.Globaltype, RP.base_globals(), eg)
  +c = RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf)
  +c1 = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[RP.i64()]], [RP.i64()])
  +d1 = RP.ctx_mem(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, [[], [RP.i64()]], [RP.i64()])
  +s0: Vd.Wasm.Stack = Vd.Wasm.Stack{[], False{}, RP.rt_v128_eq_locs()}
  +sf: Vd.Wasm.Stack = Vd.Wasm.Stack{[Vd.Wasm.Operand.val{RP.i64()}], False{}, RP.rt_v128_eq_locs()}
  +b1: List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l1_body()}]
  +b2: List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, RP.rt_v128_eq_l2_body()}]
  +r2: List<&2, Sx.Wasm.Instr> = [Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, b2}, RP.c64n(1)]
  +r1: List<&2, Sx.Wasm.Instr> = Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, b1}, r2}
  +body = RP.rt_v128_eq_pre(r1)
  +e = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, c1, s0),
    Vd.Wasm.valid.go(r1, c1, s0),
    Some{sf},
    RP.valid_rt_v128_eq_pre(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf, r1),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Vd.Wasm.valid.go(r1, c1, s0),
      Vd.Wasm.valid.go(r2, c1, s0),
      Some{sf},
      RP.valid_go_block_empty(c1, d1, [], False{}, RP.rt_v128_eq_locs(), b1, r2, {==},
        RP.valid_rt_v128_eq_b1(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)),
      Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(r2, c1, s0),
        Vd.Wasm.valid.go([RP.c64n(1)], c1, s0),
        Some{sf},
        RP.valid_go_block_empty(c1, d1, [], False{}, RP.rt_v128_eq_locs(), b2, [RP.c64n(1)], {==},
          RP.valid_rt_v128_eq_b2(ts, cn, fs, tb, lim, em, gs, tg, el, dt, rf)),
        RP.valid_go_c64n(c1, [], False{}, RP.rt_v128_eq_locs(), 1))))
  +locs: List<&2, Sx.Wasm.Valtype> = [RP.i64(), RP.i64()]
  RP.valid_code_direct(c, 5, RP.code.rt_v128_eq(), [RP.i64(), RP.i64(), RP.i64()], [RP.i64()], locs, body, sf, {==}, {==}, {==},
    RP.valid_go_cast(body, Vd.Wasm.Ctx.func(c, [RP.i64()]), c1,
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals([RP.i64(), RP.i64(), RP.i64()], True{}), Vd.Wasm.valid.locals(locs, False{}))},
      s0, Some{sf}, {==}, {==}, e),
    {==})

def RP.valid_rt_hash64(
  +et: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, +lim: Sx.Wasm.Limits, +em: List<&2, Sx.Wasm.Memtype>,
  +eg: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {RP.valid_code(RP.ctx(et, cn, ef, tb, lim, em, eg, tg, el, dt, rf), 4, RP.code.rt_hash64()) == True{} : Bool}:
  {==}

# 4. Full Linked Module Decode & Validation Proofs
# ------------------------------------------------

def RP.func_of(ty: U32, code: Dc.Wasm.Code) -> Sx.Wasm.Func:
  match code:
    case Dc.Wasm.Code{locals, body}:
      Sx.Wasm.Func{ty, locals, body}

def RP.code.id_entry() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [],
    [
      RP.c64n(0),
      RP.wrap(),
      Sx.Wasm.Instr.local_get{0},
      RP.store32(0),
      RP.c64n(0),
      RP.wrap(),
      Sx.Wasm.Instr.local_get{1},
      RP.store32(4),
      RP.c64n(0),
      Sx.Wasm.Instr.return{},
      RP.c64n(0)
    ]
  }

def RP.code.session_entry() -> Dc.Wasm.Code:
  Dc.Wasm.Code{
    [],
    [
      Sx.Wasm.Instr.local_get{1},
      Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}},
      RP.ext_u(),
      RP.wrap(),
      Sx.Wasm.Instr.if{
        Sx.Wasm.Blocktype.empty{},
        [RP.c32(0), Sx.Wasm.Instr.global_set{3}, RP.c64n(0), Sx.Wasm.Instr.return{}],
        [
          RP.c64n(0),
          RP.wrap(),
          Sx.Wasm.Instr.local_get{0},
          RP.store32(0),
          RP.c64n(0),
          RP.wrap(),
          Sx.Wasm.Instr.local_get{1},
          RP.store32(4),
          RP.c32(3),
          Sx.Wasm.Instr.global_set{3},
          RP.c64n(0),
          Sx.Wasm.Instr.return{}
        ]
      },
      RP.c64n(0),
      Sx.Wasm.Instr.return{},
      RP.c64n(0)
    ]
  }

def RP.linked_module(entry_code: Dc.Wasm.Code) -> Sx.Wasm.Module:
  Sx.Wasm.Module{
    RP.base_types(),
    [
      RP.func_of(0, RP.code.host_alloc()),
      RP.func_of(1, RP.code.host_run(8)),
      RP.func_of(3, RP.code.rt_alloc()),
      RP.func_of(3, RP.code.rt_inc()),
      RP.func_of(3, RP.code.rt_dec()),
      RP.func_of(4, RP.code.rt_reuse_fb()),
      RP.func_of(5, RP.code.rt_v128_eq()),
      RP.func_of(4, RP.code.rt_hash64()),
      RP.func_of(4, entry_code)
    ],
    [],
    [Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{Rt.Rt.u64(2, 0), None{}}}],
    [
      Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, RP.i64()}, [RP.c64(65536, 0)]},
      Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, RP.i64()}, [RP.c64(131072, 0)]},
      Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, RP.i64()}, [RP.c64n(0)]},
      Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, RP.i32()}, [RP.c32(0)]}
    ],
    [],
    [],
    [],
    None{},
    [
      Sx.Wasm.Export{Em.Emit.name.memory(), Sx.Wasm.Externidx.memory{0}},
      Sx.Wasm.Export{Em.Emit.name.alloc(), Sx.Wasm.Externidx.func{0}},
      Sx.Wasm.Export{Em.Emit.name.run(), Sx.Wasm.Externidx.func{1}}
    ]
  }

def RP.is_valid_wasm.of(m: Maybe<&2, Sx.Wasm.Module>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{mod}:
      Vd.Wasm.valid.module(mod)

def RP.is_valid_wasm(bs: List<&2, Word(8n)>) -> Bool:
  RP.is_valid_wasm.of(Dc.Wasm.decode.module(bs))

def RP.id_module_bytes() -> List<&2, Word(8n)>:
  Rtr.Router.link_fast(3n, [Rtr.Router.id_entry_unit()], [4], [Pg.Program.name.main()])

def RP.decode_id_module() ->
  {Dc.Wasm.decode.module(RP.id_module_bytes()) == Some{RP.linked_module(RP.code.id_entry())} : Maybe<&2, Sx.Wasm.Module>}:
  {==}

def RP.valid_id_module() ->
  {Vd.Wasm.valid.module(RP.linked_module(RP.code.id_entry())) == True{} : Bool}:
  {==}

def RP.is_valid_wasm_of_proof(
  +bs: List<&2, Word(8n)>, +mod: Sx.Wasm.Module,
  hdec: {Dc.Wasm.decode.module(bs) == Some{mod} : Maybe<&2, Sx.Wasm.Module>},
  hval: {Vd.Wasm.valid.module(mod) == True{} : Bool}
) -> {RP.is_valid_wasm(bs) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(bs), Some{mod}, hdec) :
    {RP.is_valid_wasm.of(_) == True{} : Bool}
  hval

def RP.id_module_decodes_and_validates() ->
  {RP.is_valid_wasm(RP.id_module_bytes()) == True{} : Bool}:
  RP.is_valid_wasm_of_proof(RP.id_module_bytes(), RP.linked_module(RP.code.id_entry()),
    RP.decode_id_module(), RP.valid_id_module())

def RP.decode_session_module() ->
  {Dc.Wasm.decode.module(Rtr.Router.emit_session_module()) == Some{RP.linked_module(RP.code.session_entry())} : Maybe<&2, Sx.Wasm.Module>}:
  {==}

def RP.valid_session_module() ->
  {Vd.Wasm.valid.module(RP.linked_module(RP.code.session_entry())) == True{} : Bool}:
  {==}

def RP.session_module_decodes_and_validates() ->
  {RP.is_valid_wasm(Rtr.Router.emit_session_module()) == True{} : Bool}:
  RP.is_valid_wasm_of_proof(Rtr.Router.emit_session_module(), RP.linked_module(RP.code.session_entry()),
    RP.decode_session_module(), RP.valid_session_module())
