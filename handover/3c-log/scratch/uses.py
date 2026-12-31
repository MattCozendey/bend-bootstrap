import bendlib as B,collections,sys,re
fs=B.load(); R=B.ROOT+'/'
def uses(path):
    p=B.norm(R+path); u=collections.defaultdict(lambda: collections.Counter())
    for q,f in fs.items():
        for m in B.tokens(f):
            t=m.group(); a,r,z=B.resolve(fs,f,t)
            if a==p and r in fs[p].defs and not(q==p and f.text[m.start()-4:m.start()] in('def ','law ')): u[r][q[len(R):]]+=1
    return u
if __name__=='__main__':
    for path in sys.argv[1:]:
        u=uses(path); print('##',path)
        for n in fs[B.norm(R+path)].defs: print(f'  {n:14}',sum(u[n].values()),' '.join(f"{k.split('/')[-1][:-5]}:{v}" for k,v in u[n].most_common(9)))
