#!/bin/bash
# c.sh NAME FILE.. [-- REGEX] : chk.sh with a slot, in proofs/
n=$1; shift; f=$1; shift
bash REPOS/bb-merge/roles-codec/.cache/merge/job.sh rc$n ${SLOT:--Light} "bash /mnt/REPOS/bb-merge/roles-codec/.cache/merge/chk.sh src/Targets/shared/roles/proofs/$f $*"
