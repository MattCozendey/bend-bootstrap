# books.sh WORK: the text of our whole book, and smaller books cut from it: WORK/main.bendtt, WORK/g_NAME.bendtt
W=$(realpath "$1"); cd "$(dirname "$0")/../../../.."; ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
[ -f "$W/main.bendtt" ] || bun bend/bend2/main.ts src/main.bend -o "$W/main.bendtt" || exit 1
python3 - "$W" <<'P'
import re,sys
W=sys.argv[1]; b=open(W+'/main.bendtt','rb').read(); st=[m.start() for m in re.finditer(rb'(?m)^\S',b)]+[len(b)]
ch=[b[st[i]:st[i+1]] for i in range(len(st)-1)]; nm=[c.split(b' ',1)[0] for c in ch]; ix={n:i for i,n in enumerate(nm)}
tok=re.compile(rb'(?<!\.)(?<![\w])[A-Za-z_][\w.]*'); use=[{ix[t] for t in set(tok.findall(c)) if t in ix} for c in ch]
# a group of defs, with all that they use
for tag,p in (('names',rb'Compiler_2f_Names'),('emit',rb'Compiler_2f_Emit'),('arrget',rb'Compiler_2f_Runtime_2f_proofs_2f_arr__get'),('incr',rb'Incremental')):
  seen={i for i,n in enumerate(nm) if n.startswith(p)}; q=list(seen)
  while q:
    for j in use[q.pop()]:
      if j not in seen: seen.add(j); q.append(j)
  open(f'{W}/g_{tag}.bendtt','wb').write(b''.join(ch[i] for i in sorted(seen))); print(tag,len(seen),'defs')
P
