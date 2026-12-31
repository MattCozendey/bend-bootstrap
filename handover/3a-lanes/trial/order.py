import struct,collections,subprocess,sys
b=open(sys.argv[1],'rb').read(); n=len(b)//4; w=struct.unpack(f'<{n}I',b)
if w[0]!=119734787: n=w[1]; w=w[2:2+n]
i=5;ids={};use=collections.Counter();order=[]
while i<n:
    l,o=w[i]>>16,w[i]&65535
    if o==43: ids[w[i+2]]=w[i+3]; order.append(w[i+3])
    # operands that are ids of constants, by the ops of the emitter
    elif o in(128,130,132,134,137,199,197,198,196,194,170,171,176,174,205): use.update(w[i+3:i+l])
    elif o==169: use.update(w[i+3:i+l])
    elif o==65: use.update(w[i+4:i+l])
    elif o==62: use.update([w[i+2]])
    elif o==251: use.update([w[i+1]])
    elif o==61 and l==4: pass
    i+=l
u=collections.Counter({ids[k]:v for k,v in use.items() if k in ids})
t=sum(u.values()); pos=lambda q:sum((q.index(k)+1)*v for k,v in u.items())
best=[0,1]+[k for k,_ in u.most_common() if k not in(0,1)]
print(t,'lookups; tests now',pos(order),'by use',pos(best),'| first ones',u.most_common(24))
for m in (4,8,16,24): 
    q=best[:m]+[k for k in order if k not in best[:m]]; print(m,'first by use:',pos(q))
print(best[:16])
