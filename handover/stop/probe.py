# probe.py LOG..: what the lanes did, from the lines of the probe host: dispatches of each mode, the stops, and how many helpers ran in mode 2
import re,sys
for f in sys.argv[1:]:
    M={};run=0;st={i:0 for i in range(8)};own=0;coll=0;n=0;segs=[];last=None;H=0
    for l in open(f):
        m=re.match(r'(\d+) st(\d+) m(\d) \| own(\d+) stops(\d+) left(\d+) sp(\d+) mode(\d+) ent(\d+)',l)
        if not m: continue
        n+=1; mode=int(m[8]); M[mode]=M.get(mode,0)+1
        if mode==2 and int(m[7])>1: coll+=1
        if mode!=last: segs.append([mode,0]); last=mode
        segs[-1][1]+=1
        if mode==2:
            hs=re.findall(r' \d+:s(\d)',l); H+=len(hs)
            for h in hs: st[int(h)]+=1
    print(f,n,'dispatches; by mode (2 many, 4 stop, 0 none, 3 off)',M,'| lane 0 in the runtime in mode 2:',coll,'| helpers in mode 2: run',f'{st[1]/max(H,1):.0%}','result waits',f'{st[2]/max(H,1):.0%}','idle',f'{(st[3]+st[0])/max(H,1):.0%}','| parts',' '.join(f'{a}:{b}' for a,b in segs)[:200])
