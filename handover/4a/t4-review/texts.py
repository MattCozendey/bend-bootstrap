# usage: texts.py REPO OLD NEW OUT: the statement texts of the frozen theorems at two commits (NEW "." is the worktree)
import subprocess,re,sys,os,json
repo,old,new,out=sys.argv[1:5]
names=[l.split()[0] for l in open(f'{repo}/frozen/statements.txt') if l.strip()]
def files(rev):
    if rev=='.':
        for d,_,fs in os.walk(f'{repo}/src'):
            for f in fs:
                if f.endswith('.lean'):
                    p=os.path.join(d,f); yield os.path.relpath(p,repo).replace('\\','/'),open(p,encoding='utf8').read()
    else:
        ls=subprocess.run(['git','-C',repo,'ls-tree','-r','--name-only',rev,'src'],capture_output=True,text=True).stdout.split('\n')
        for f in ls:
            if f.endswith('.lean'):
                yield f,subprocess.run(['git','-C',repo,'show',f'{rev}:{f}'],capture_output=True).stdout.decode('utf8')
def find(rev):
    r={}
    for f,t in files(rev):
        for n in names:
            for m in re.finditer(r'^(?:@\[[^\]]*\] *)?(?:sound |protected |private )*theorem (?:_root_\.)?(?:\w+\.)*?'+re.escape(n)+r'(?=[\s:({\[])',t,re.M):
                rest=t[m.start():]
                e=re.search(r'\s:=(\s|$)|\n  \||\n\n',rest)
                r.setdefault(n,[]).append((f,t[:m.start()].count('\n')+1,rest[:e.start()].rstrip()))
    return r
a,b=find(old),find(new)
with open(out,'w',encoding='utf8') as o:
    for n in names:
        o.write(f'##{n}\n')
        for tag,r in (('OLD',a),('NEW',b)):
            for f,l,s in r.get(n,[('MISSING',0,'')]): o.write(f'{tag} {f}:{l}\n{s}\n')
same=[n for n in names if [s for _,_,s in a.get(n,[])]==[s for _,_,s in b.get(n,[])]]
print('missing',[n for n in names if n not in a or n not in b]); print('multi',[n for n in names if len(a.get(n,[]))>1 or len(b.get(n,[]))>1])
print('same text',len(same),same); print('text differs',[n for n in names if n not in same])
