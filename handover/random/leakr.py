import sys; P,SE,sd,mode=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; sys.argv=['x','none','0',str(sd)]; exec(open(__file__.replace('leakr','runc')).read().split('G=jobs()')[0])
r=random.Random(sd); end=time.time()+SE; N=K=B=0; worst=0; ex=[]
while time.time()<end:
    if 'leak' in P: v=(3+r.randrange(5),r.choice([50,300,1000,3000,9000]),r.randrange(10**6),r.randrange(4))
    else: v=GEN['later'](r)
    rr=','.join(f'{r.choice([200,500,1000,2000,5000])}:{r.choice([2,3,4,8,16])}' for _ in range(r.randint(1,3))); m=2048 if mode=='big' else 33+r.randrange(60)
    x,o,e=run(P,v,rr,m); N+=1; l=[int(q) for q in re.findall(r'CASE FALSE LEAK.*counts (\d+)',e)]
    if l: K+=1; worst=max(worst,max(l)); ex.append((v,m,rr,max(l),x))
    if x!=0 or o!=want(P,v): B+=1; print('NOT RIGHT',v,m,rr,'exit',x)
print(P,mode,N,'runs',K,'with a leak, most pages',worst,'not right',B,ex[:2])
