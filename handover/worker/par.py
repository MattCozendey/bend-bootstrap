import sys
t=open(sys.argv[1]).read().split("\n"); d=0; start=0
for i,l in enumerate(t,1):
  if l.startswith('#'): continue
  if l.startswith('def ') : 
    if d: print("unbalanced before",i,d,"since",start)
    d=0; start=i
  for c in l:
    d+= (c in '({[')-(c in ')}]')
    if d<0: print("neg",i); d=0
if d: print("end",d,"since",start)
