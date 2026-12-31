#!/usr/bin/env python3
# size-join.py WORKTREE OTHER   merges OTHER into the worktree, so that the names of numbers never make a conflict, then names the numbers. No commit.
# size-join.py WORKTREE         only names the numbers (after conflicts were resolved by hand, or in new work), and audits it.
import sys,subprocess,os,importlib.util,tempfile
HERE=os.path.dirname(os.path.abspath(__file__)); W=os.path.abspath(sys.argv[1])
git=lambda *a,**k:subprocess.run(['git','-C',W,*a],capture_output=True,text=True,encoding='utf8',**k)
py=sys.executable
if len(sys.argv)>2:
    if git('status','--porcelain','--untracked-files=no').stdout.strip(): sys.exit('commit or undo your own changes first')
    attrs=os.path.join(HERE,'size-attrs'); open(attrs,'w').write('*.bend merge=nums\n')
    q=lambda p:p.replace('\\','/')
    r=git('-c',f'core.attributesFile={q(attrs)}','-c',f'merge.nums.driver="{q(py)}" "{q(HERE)}/size-driver.py" %O %A %B %P','merge','--no-ff','--no-commit',sys.argv[2])
    print(r.stdout[-1500:],r.stderr[-1500:])
    if git('rev-parse','-q','--verify','MERGE_HEAD').returncode: sys.exit('no merge is open')
un=git('diff','--name-only','--diff-filter=U').stdout.split()
if un: print('CONFLICTS that you resolve by hand (numbers are written out in them), then run this again without OTHER:'); [print('  ',x) for x in un]; sys.exit(1)
git('add','-A','src'); tree=git('write-tree').stdout.strip()
bash=subprocess.run(['git','-C',W,'ls-files','src'],capture_output=True,text=True,encoding='utf8').stdout.split()
s=importlib.util.spec_from_file_location('n',os.path.join(HERE,'size-names.py')); nn=importlib.util.module_from_spec(s); s.loader.exec_module(nn)
out=[f for f in bash if nn.allowed(f)]
lst=os.path.join(tempfile.gettempdir(),f'size-files-{os.getpid()}.txt'); open(lst,'w').write('\n'.join(out))
r=subprocess.run([py,os.path.join(HERE,'size-nums.py'),os.path.join(W,'src'),'16','@'+lst],capture_output=True,text=True); os.remove(lst)
if r.returncode: sys.exit(r.stderr)
ch=[l for l in r.stdout.splitlines() if l[0]!='0' and not l.startswith('names')]; print('files with new names of numbers:',len(ch))
sys.exit(subprocess.run([py,os.path.join(HERE,'size-audit.py'),W,tree,'-q']).returncode)
