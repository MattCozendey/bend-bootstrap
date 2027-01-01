Re-check of the whole book with our own solver. Nothing is proven or edited here.

Machine 1 runs the lists a1 and a2, machine 2 runs b1 and b2, both lists of a machine at the same time:
  nohup python3 handover/tools/recheck.py handover/recheck/a1.txt a1.out 20 >a1.log 2>&1 &
  nohup python3 handover/tools/recheck.py handover/recheck/a2.txt a2.out 20 >a2.log 2>&1 &
A lot that is too big is halved by the tool itself. It can be started again: files with a line "ok" are not asked twice.
The result of interest: grep -v '^ok' on the .out files (lines "refused", "unknown", "nobook", "rror", TIMEOUT). The last line is ALLDONE.
