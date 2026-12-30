import Base
import ../../Compiler/shared.bend as Cfg
import ../../Compiler/Runtime/impl.bend as Rt

def limits() -> Cfg.Limits:
  Cfg.Limits{
    Cfg.Inline{Cfg.Count.of(240), Cfg.Count.of(600), Cfg.Count.of(24), Cfg.Count.of(48)},
    Cfg.Template{Cfg.Count.of(512), Cfg.Count.of(100000), Cfg.Count.of(64), Cfg.Count.of(8)},
    Cfg.Calls{Cfg.Count.of(64), Cfg.Count.of(8), Cfg.Count.of(12), Cfg.Count.of(38), Cfg.Count.of(64), Cfg.Count.of(100)},
    Cfg.Search{Cfg.Count.of(48), Cfg.Count.of(64), Cfg.Count.of(96), Cfg.Count.of(400), Cfg.Count.of(24), Cfg.Count.of(24)},
    Cfg.Budget{Cfg.Count.of(256), Cfg.Count.of(10000), Cfg.Count.of(400), Cfg.Count.of(8)},
    Cfg.Cost{Cfg.Count.of(1000), Cfg.Count.of(8), Cfg.Count.of(100000), Cfg.Count.of(1000)},
    Cfg.Count.of(1024), Cfg.Count.of(24)}

def layout() -> Rt.Layout:
  Rt.Layout{1024, 262144, 64, 65536, 33, 16, 134217727, 7n}
