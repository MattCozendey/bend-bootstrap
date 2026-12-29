# How a run of a machine ends
# ===========================

import Base

# the end, after the requests; a request with no response left, the last one of the requests; no
# more memory; no more call stack; the machine refuses the program; the program says that it has
# no result; what the model of the machine does not cover, or what its spec leaves undefined; a
# trap; or no end within the fuel
type Outcome is Data:
  Outcome.halt{reqs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>}
  Outcome.yield{reqs: List<&2, List<&2, Word(8n)>>}
  Outcome.out_of_memory{}
  Outcome.out_of_stack{}
  Outcome.refused{}
  Outcome.no_result{}
  Outcome.unsupported{}
  Outcome.trap{}
  Outcome.not_done{}
