set -u
cd "$(cat .cache/merge/path)"
p=src/Targets/Spirv/Link/proofs
q=src/Targets/Spirv/proofs
s=src/Targets/Spirv/Machine/proofs/host/settle.bend
h=src/Targets/Spirv/Link/proofs/host_step.bend
t=src/Targets/Spirv/Link/proofs/turn.bend
m=src/Targets/Spirv/Model/impl.bend
v=src/Targets/Spirv/Machine/proofs/host/serve.bend
bun tools/bend-synth/preflight.ts "$s" "$m" "$v" src/Targets/Spirv/Link/proofs/step.bend src/Targets/Spirv/Link/proofs/host_step.bend src/Targets/Spirv/Link/proofs/turn.bend src/Targets/Spirv/Link/proofs/control.bend src/Targets/Spirv/Link/proofs/grow.bend src/Targets/Spirv/Link/proofs/cells.bend src/Targets/Spirv/Link/proofs/exp.bend src/Targets/Spirv/Link/proofs/ins_step.bend src/Targets/Spirv/Link/proofs/boot.bend src/Targets/Spirv/Link/proofs/decode_prog.bend src/Targets/Spirv/Link/proofs/session.bend src/Targets/Spirv/Link/proofs/laws.bend src/Targets/Spirv/proofs/modules.bend || bad=1
export CHK_TIMEOUT=300
bad=0
bash tools/bend-synth/chk.sh "$m" '^(Spirv\.has|Spirv\.write|Spirv\.put|Spirv\.input|Spirv\.is_short)' || bad=1
bash tools/bend-synth/chk.sh "$s" '^(put|Put|pick\.still)' || bad=1
bash tools/bend-synth/chk.sh "$v" '^input' || bad=1
python3 - <<'PY'
import pathlib,re
p=pathlib.Path("src/Targets/Spirv/Link/proofs")
q=p.parent.parent/"proofs"
for n in ('step','host_step','turn','control','grow','cells','exp','ins_step','boot','decode_prog','session','laws','modules','laws2'):
  f=(q/'laws.bend' if n=='laws2' else q/'modules.bend' if n=='modules' else p/(n+'.bend'))
  content=f.read_text()
  terms=[]
  for m in re.finditer(r'(?ms)^def ([^(]+).*?(?=^(?:def |law |type )|\Z)',content):
    if re.search(r'\b(ts|turns|rounds|ts[0-9]) *: List<&2, (?:Nat|Sv\.Spirv\.Round)>|Spirv\.Driver|driver\.rounds|List<&2, Sv\.Spirv\.Round>, ts =>|^def accepted\(|^def Ls\.a_run_|^def turn\.host\.copy\(|^def turn\.input\.empty\(|^def turn\.instr0\.go\(|^def turn\.to\.run\.branch\(|^def input\.empty\.put\(|^def serve\.input\.|^def spirv\.has\.ok\(|^def len\.le\.byte_words8\(|\bLw\.Bound\(|lw\.bound\.mono|\bSpirv\.rest\(',m[0]):
      terms.append(m[1])
  print(n,len(terms),terms)
  pathlib.Path('.cache/merge/defs-'+n).write_text('\n'.join(terms)+'\n')
PY
for n in step host_step turn control grow cells exp ins_step boot session laws modules laws2; do
 f=$p/$n.bend
 if [ "$n" = "modules" ]; then f=$q/modules.bend; fi
 if [ "$n" = "laws2" ]; then f=$q/laws.bend; fi
 ds=$(paste -sd'|' ".cache/merge/defs-$n" | sed 's/\./\\./g')
 if [ "$n" = "laws" ]; then ds=".*"; fi
 bash tools/bend-synth/chk.sh "$f" "^($ds)$" || bad=1
done
bash tools/bend-synth/remaining.sh
f=src/Targets/Spirv/Link/proofs/decode_prog.bend
bash tools/bend-synth/chk.sh "$f" '^(run\.refused(\.of)?|run\.eq\.host(\.of)?|run\.ends|run\.early|run\.goes_on)$' || bad=1
echo "bad $bad"
exit $bad
