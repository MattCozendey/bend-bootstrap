# defs that my files lost against HEAD, header changes, and who still names a lost def
import re,subprocess,os,sys
own=re.compile(r'^src/(Compiler/(.*/)?proofs/|Theory/proofs/|Solver/Core/proofs/|Targets/Wasm/Link/proofs/(ops|sim|asks)_[^/]*$|Targets/Wasm/shared/proofs/|Targets/Spirv/Machine/proofs/)')
no=re.compile(r'^src/Targets/[^/]+/Build/')
g=lambda *a: subprocess.run(['git',*a],capture_output=True).stdout.decode('utf8')
ch=[f for f in g('diff','--name-only','HEAD').split() if own.match(f) and not no.match(f)]
new=[f for f in g('ls-files','-o','--exclude-standard').split() if own.match(f)]
H=lambda s:{m[1]:' '.join(m[0].split()) for m in re.finditer(r'(?ms)^(?:def|type) ([\w.]+).*?:$(?=\n)',s)}
bend=[os.path.join(d,f).replace('\\','/') for d,_,fs in os.walk('src') for f in fs if f.endswith('.bend')]
T={p:open(p,encoding='utf8').read() for p in bend}
users=set()
for f in ch:
    o=H(g('show','HEAD:'+f)); n=H(T[f]) if f in T else {}
    lost=[k for k in o if k not in n]; diff=[k for k in o if k in n and o[k]!=n[k]]
    if diff: print('HEADER CHANGED',f,diff)
    if lost: print('lost',f,len(lost),lost[:4])
    for k in lost:
        if re.search(r'(?<![\w.])'+re.escape(k)+r'(?![\w.])',T.get(f,'')): print('  STILL NAMED in own file',f,k)
        for p,s in T.items():
            for m in re.finditer(r'(?m)^import (\S+) as (\w+)',s):
                if os.path.normpath(os.path.join(os.path.dirname(p),m[1])).replace('\\','/')==f:
                    if re.search(r'(?<![\w.])'+m[2]+r'\.'+re.escape(k)+r'(?![\w.])',s): print('  STILL NAMED',p,m[2]+'.'+k)
    if lost:
        for p,s in T.items():
            for m in re.finditer(r'(?m)^import (\S+) as',s):
                if os.path.normpath(os.path.join(os.path.dirname(p),m[1])).replace('\\','/')==f: users.add(p)
open(sys.argv[1],'w',newline='\n').write('\n'.join(sorted(set(ch+new)|users))+'\n')
print(len(ch),'changed',len(new),'new',len(users),'importers of files with a lost def')
