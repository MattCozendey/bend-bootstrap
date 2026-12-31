# the least M without a fail, from the need down
for a in "$@"; do for mode in 0 1; do best=none; for d in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do r=$(./mem $a MODE=$mode M=-$d); case "$r" in *" 0 fails"*) best=$(echo "$r" | sed 's/.*\(need .*\) states.*/\1/');; *) break;; esac; done; echo "$a mode $mode: least $best"; done; done
