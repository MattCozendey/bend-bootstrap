# lanes.py LOG FROM TO STEP: one short part for each dispatch of a probe log: lane 0 (mode, entries/offered/ready to offer, turns in the runtime by sp),
# and for each other lane its state (0 free, 1 runs, 4 leaves), entries and offered ones
import re,sys
f,a,b,st=sys.argv[1],*map(int,sys.argv[2:5]); out=[]
for l in open(f):
    m=re.match(r'(\d+) .* sp(\d+) mode(\d) ent(\d+) fc(\d+) rip(\d+)',l)
    if not m or not a<=int(m[1])<=b or int(m[1])%st: continue
    out.append(f'{m[1]:>5} m{m[3]} {m[4]}/{m[5]}/{m[6]}'+('*' if int(m[2])>1 else ' ')+'| '+' '.join(f'{s}.{e}.{o}' for s,e,o in re.findall(r' \d+:s(\d)e(\d+)f(\d)',l)))
for i in range(0,len(out),2): print('   '.join(out[i:i+2]))
