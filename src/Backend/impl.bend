import Base

# Backend
# =======
#
# Target-agnostic compilation seams: per-def relocatable CompiledUnit for
# incremental linking, Offload.Kind for composite Host+Device targets, and
# Router.Route for routing between the fast backend and the proven fallback.

# per-def relocatable compiled artifact, cached independently of linking
type CompiledUnit is Data:
  CompiledUnit{
    id: U32,
    body_hash: Word(64n),
    deps: List<&2, U32>,
    code: List<&2, Word(8n)>,
    origin: U32
  }

# execution placement for composite targets (e.g. Host CPU + GPU device)
type Offload.Kind is Data:
  Offload.Kind.host{}
  Offload.Kind.device{}

# backend dispatch choice (fast native/supercompiled path vs proven fallback)
type Router.Route is Data:
  Router.Route.fast{}
  Router.Route.fallback{}
