# usage: gh-reach.py BASE COMMIT [--add]   in a worktree. Names the .bend files that are new or changed since BASE and that src/main.bend does not reach,
# so that a check would say nothing about them. --add: imports them in src/main.bend of the worktree (only for the branches checks/**)
import subprocess,re,sys,posixpath
run=lambda *a: subprocess.run(['git',*a],capture_output=True).stdout.decode('utf8')
def reach(ref):
    files={f for f in run('ls-tree','-r','--name-only',ref,'src').split('\n') if f.endswith('.bend')}
    imp={}
    for l in run('grep','-hE','--full-name','-H',r'^import \.',ref,'--','src').split('\n'):
        m=re.match(r'[^:]+:([^:]+):import (\.\S+)',l)
        if m: imp.setdefault(m[1],[]).append(posixpath.normpath(posixpath.join(posixpath.dirname(m[1]),m[2])))
    seen=set(); st=['src/main.bend']
    while st:
        f=st.pop()
        if f in files and f not in seen: seen.add(f); st+=imp.get(f,[])
    return files,seen,imp
base,ref=sys.argv[1:3]
files,seen,imp=reach(ref)
changed=[f for f in run('diff','--name-only','--diff-filter=AM',base,ref,'--','src').split('\n') if f.endswith('.bend') and '/tests/' not in f and '/bench' not in f]
out=[f for f in changed if f not in seen]
roots=[f for f in out if not any(f in imp.get(g,[]) for g in out)]
print(f'{len(files)} files, {len(seen)} in the book, {len(out)} new or changed files outside of it')
for f in out: print('  OUTSIDE',f)
if '--add' in sys.argv and roots:
    s=open('src/main.bend',encoding='utf8',newline='').read(); k=s.index('\ndef main(')
    s=s[:k].rstrip('\n')+'\n'+''.join(f'import ./{f[4:]} as Checked{i}\n' for i,f in enumerate(roots))+s[k:]
    open('src/main.bend','w',encoding='utf8',newline='').write(s); print('  added to the book of this check:',len(roots),'roots')
