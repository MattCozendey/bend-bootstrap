H=$(cd "$(dirname "$0")" && pwd); cd "${LANES:-.}"
for j in "arrpages 260 21" "arrays 260 22" "pages 340 0" "memory 260 23" "usual 200 11" "later 160 24"; do set -- $j; free -m | awk 'NR==2{if($7<3000)exit 1}' || { echo "LOW MEMORY before $1"; sleep 30; }; taskset -c 2,3 python3 $H/runc.py $1 $2 $3 2>&1; done; echo ALL DONE
