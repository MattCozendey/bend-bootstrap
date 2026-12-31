S=SCRATCH; M=REPO/.cache/merge
cd WORKTREE
python $S/host/gen.py $S/host/laws.txt $M/sup3b-host.bend
mv -f $M/sup3b-hlaws.log $M/sup3b-hlaws.old.log 2>/dev/null
bash $M/sup3b-run.sh hlaws "cp \$M/sup3b-host.bend src/host_lemmas.bend; tools/bend-synth/chk.sh src/host_lemmas.bend $1; rm -f src/host_lemmas.bend" 90 > /dev/null
grep -vE '^CHECK|^\$ sh|oom_kill|^start|^[0-9]+$|^Windows' $M/sup3b-hlaws.log | cut -c1-1200
