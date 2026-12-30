import Base
import ../../Compiler/shared.bend as Cfg
import ../../Compiler/Runtime/impl.bend as Rt

def limits() -> Cfg.Limits:
  Cfg.Limits{
    Cfg.Inline{240n, 600n, 24n, 48n},
    Cfg.Template{512n, 100000n, 64n, 8n},
    Cfg.Calls{64n, 8n, 12n, 38n, 64n, 100n},
    Cfg.Search{48n, 64n, 96n, 400n, 24n, 24n},
    Cfg.Budget{256n, 10000n, 400n, 8n},
    Cfg.Cost{1000n, 8n, 100000n, 1000n},
    1024n, 24n}

def layout() -> Rt.Layout:
  Rt.Layout{1024, 262144, 64, 65536, 33, 16, 134217727, 7n}
