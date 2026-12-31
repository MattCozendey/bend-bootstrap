# in the merge of main-line into the widths: takes a conflict only when both sides are the same text after main-line's settings and the new name rounds
import re,subprocess
fs=subprocess.run(['git','diff','--name-only','--diff-filter=U'],capture_output=True,text=True).stdout.split()
def ren(s): return re.sub(r'(?<![\w.])turns(?![\w.(])','rounds',s)
def bare(s): return re.sub(r'~(Tune\.layout\(\)|Tune\.limits\(\)|Lyt\.memory|Tune\.memory), |~Tune\.(layout|limits)\(\)','',s)
left=0
for f in fs:
    b=open(f,encoding='utf-8',newline='').read(); crlf='\r\n' in b; b=b.replace('\r\n','\n')
    n=[0,0]
    def go(m):
        global left
        wid,mainl=m[1],m[2]
        if bare(ren(mainl))==bare(wid): n[0]+=1; return ren(mainl)
        a,c=wid.split('\n'),mainl.split('\n')
        if all(x.startswith('import ') or not x for x in a+c): n[0]+=1; return mainl+wid
        n[1]+=1; left+=1; print('OPEN',f)
        A,B=bare(wid).split('\n'),bare(ren(mainl)).split('\n')
        if len(A)==len(B):
            for i,(x,y) in enumerate(zip(A,B)):
                if x!=y: print('  WIDTHS|'+wid.split('\n')[i]); print('  MAIN  |'+mainl.split('\n')[i])
        else: print('  WIDTHS|'+wid[:2500].replace('\n','\n  WIDTHS|')); print('  MAIN  |'+mainl[:2500].replace('\n','\n  MAIN  |'))
        return m[0]
    b=re.sub(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',go,b,flags=re.S)
    print(f,'taken',n[0],'open',n[1])
    open(f,'w',encoding='utf-8',newline='').write(b.replace('\n','\r\n') if crlf else b)
print('left',left)
