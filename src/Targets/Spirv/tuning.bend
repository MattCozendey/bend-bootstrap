import Base
import ../../Compiler/shared.bend as Cfg
import ../../Compiler/Runtime/impl.bend as Rt

def limits() -> Cfg.Limits:
  Cfg.Limits{
    Cfg.Inline{U32.to_nat(240), U32.to_nat(600), 24n, 48n},
    Cfg.Template{U32.to_nat(512), 100000n, 64n, 8n},
    Cfg.Calls{64n, 8n, 12n, 38n, 64n, U32.to_nat(100)},
    Cfg.Search{48n, U32.to_nat(64), U32.to_nat(96), U32.to_nat(400), 24n, 24n},
    Cfg.Budget{U32.to_nat(256), U32.to_nat(10000), U32.to_nat(400), 8n},
    Cfg.Cost{U32.to_nat(1000), 8n, U32.to_nat(100000), U32.to_nat(1000)},
    U32.to_nat(1024), 24n}

def layout() -> Rt.Layout:
  Rt.Layout{1024, 262144, 64, 65536, 33, 16, 134217727, 7n}
