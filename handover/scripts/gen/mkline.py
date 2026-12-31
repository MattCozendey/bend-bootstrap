# mkline.py: writes line.bend from line.tpl
import re
from talkhead import *
SAYS=['begin{+a1}','response{+a1}','submit{+a1, +a2}','cancel{+a1}','local{+a1}','value{+a1, +a2}','evict{+a1}','welcome{+a1}']
t=open('line.tpl').read()
def ab(m):
    name,ty=m.group(1).split('|',1)
    return ''.join(f"    case Some{{Ro.Say.{s}}} h1:\n      Empty.absurd({ty.replace('@','Ro.Say.'+s.replace('+',''))}, h1)\n" for s in SAYS[2:])
t=re.sub(r"^ABS\{(.*)\}\n",ab,t,flags=re.M)
def sy(m): return ''.join(m.group(1).replace('@','Ro.Say.'+s)+'\n' for s in SAYS)
t=re.sub(r"^SAY\{(.*?\n.*?)\}\n(?=\n)",sy,t,flags=re.M|re.S)
# Input is used by Word
i=t.index('def Inp('); j=t.index('\n\n',i)+2; blk=t[i:j]; t=t[:i]+t[j:]; k=t.index('# main waits for this word'); t=t[:k]+blk+t[k:]
open(B0+'line.bend','w').write(t)
