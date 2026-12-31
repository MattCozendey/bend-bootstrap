# sup3b-bisect.sh FILE: the first def of FILE (a path below src) that the front end cannot say, by cutting the file after each def
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
f=src/$1; d=$(dirname $f)
python3 - $f <<'P'
import sys,re
t=open(sys.argv[1]).read(); s=[m.start() for m in re.finditer(r'^(def|type|law) ',t,re.M)]; open('/tmp/cuts','w').write("\n".join(map(str,s[1:]+[len(t)])))
P
try() { head -c $1 $f > $d/zz_cut.bend; printf 'import Base\nimport ./%s as R\nimport ./Targets/shared/proofs/reach.bend as Fill\n\ndef main() -> Nat:\n  0n\n' "${d#src/}/zz_cut.bend" > src/zz_b.bend
  UNCHECKED=1 bun tools/compile.ts src/zz_b.bend .cache/merge/zz_b.bendtt 2>&1 | grep -v "^$" | tail -1; }
mapfile -t c < /tmp/cuts; lo=-1; hi=$((${#c[@]}-1))
echo "whole: $(try ${c[$hi]})"
while [ $((hi-lo)) -gt 1 ]; do m=$(((lo+hi)/2)); r=$(try ${c[$m]}); if echo "$r" | grep -q "Error"; then hi=$m; last="$r"; else lo=$m; fi; done
echo "$last"; [ $hi = 0 ] && a=0 || a=${c[$((hi-1))]}; head -c ${c[$hi]} $f | tail -c +$((a+1)) | head -5 | cut -c1-600
rm -f $d/zz_cut.bend src/zz_b.bend
