import json,re,sys
sys.argv=['x','.','src/Compiler/Select/proofs/sim_block.bend','plain.body','fast.body']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open('handover/tools/any/clos.py').read())
