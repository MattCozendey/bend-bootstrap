import re,sys
s=open(sys.argv[1],encoding='utf8').read()
bs=re.split(r'\n(?=error: )',s)[1:]
print(len(bs),'errors')
for b in bs[:int(sys.argv[2])]:
    ls=b.split('\n')
    if len(ls)>45: ls=ls[:6]+['   ...']+ls[-34:]
    print('\n'.join(l[:500] for l in ls)); print('-----')
