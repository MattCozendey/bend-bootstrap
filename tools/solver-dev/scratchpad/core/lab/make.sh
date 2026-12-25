# make.sh WORK: the text of lab.bend, WORK/lab.bendtt
L=$(realpath "$(dirname "$0")"); R=$(realpath "$L/../../../../.."); cp "$L/lab.bend" "$1/lab.bend"; cd "$1"
python3 - <<'E'
import re
t=open('lab.bend').read()
t=re.sub(r'(?m)^def (\w+)\((.*)\) -> (\{.*\}):\n  \?TODO', lambda m:f'def LAW_{m[1]}({m[2]}) -> Data:\n  {m[3]}',t)
open('gen.bend','w').write(t)
E
ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000; rm -f gen.bendtt; bun "$R"/bend/bend2/main.ts gen.bend -o gen.bendtt 2>&1 | head -20
python3 - <<'E'
import re
t=open('gen.bendtt').read()
def f(m):
    name,ty,body=m[1],m[2],m[3]
    pre=re.match(r'(λ[-+]?x\d+ => )*',body.strip())[0]; lam=re.findall(r'λ([-+]?)(x\d+) => ',pre); b=body.strip()[len(pre):]
    al=re.findall(r'∀([-+]?)(x\d+)',ty); assert len(al)==len(lam),(name,ty,body[:200])
    ty=ty[:ty.rindex('*')]; 
    # the names of the λ in the place of those of the ∀
    b=re.sub(r'\bx(\d+)\b',lambda k:'x'+k[1],b)
    m2={l[1]:a[1] for l,a in zip(lam,al)}
    b=re.sub(r'(?<![A-Za-z_.])x\d+\b',lambda k:m2.get(k[0],k[0]+'0') if True else '',b)
    return f'{name} : {ty}{b} =\n  {{==}}\n'
t=re.sub(r'(?m)^LAW__(\w+) : (.*) =\n  (.*)\n',f,t)
open('lab.bendtt','w').write(t)
E
