# adjusts the closing brackets at the end of a def when only their number is wrong
import re,sys
p=sys.argv[1]; s=open(p,encoding='utf-8').read()
out=[]
for d in re.split(r'(?m)(?=^def )',s):
    m=re.match(r'(def .*?:\n)(.*?)(\n*(?:#.*\n*)*)$',d,re.S) if d.startswith('def ') else None
    if m:
        code=re.sub(r'#.*','',m[2]); 
        n=code.count('(')-code.count(')'); k=code.count('{')-code.count('}')
        if n and not k:
            b=m[2]
            if n>0: b+=')'*n
            else:
                assert b.endswith(')'*-n),d[:60]; b=b[:n]
            print(d.split('(')[0],n); d=m[1]+b+m[3]
        elif k: print('BRACES',d.split('(')[0],n,k)
    out.append(d)
open(p,'w',encoding='utf-8',newline='\n').write(''.join(out))
