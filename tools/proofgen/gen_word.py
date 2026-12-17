import sys, re
p=sys.argv[1]
s=open(p,encoding='utf-8').read()
ATTR={
 'next':('U32','Lg.St.next({})','up.set_next','up.with_regs_next'),
 'fixed':('Lg.St.Fixed','Lg.St.fixed({})','up.set_fixed','up.with_regs_fixed'),
 'out':('List<&2, Word(8n)>','Lg.St.out({})','up.set_out','up.with_regs_out'),
 'outn':('U32','Lg.St.outn({})','up.set_outn','up.with_regs_outn'),
 'stat':('Nat','R.Stat({})','up.set_stat','up.with_regs_stat'),
 'cells':('Cr.Cir.Cells','Lg.St.cells({})','up.set_cells','up.with_regs_cells'),
}
def chain(attr, ch):
  T,acc,setl,basel=ATTR[attr]
  def go(i):
    if i==len(ch): return '%s(st, RS0)'%basel
    st,pr,r,w=ch[i]
    return 'Equal.trans(%s, %s, %s, %s, %s(%s, %s, %s), %s)'%(T,acc.format(st),acc.format(pr),acc.format('st'),setl,pr,r,w,go(i+1))
  return go(0)
def svchain(ch):
  def go(i):
    if i==len(ch): return 'up.with_regs_idem(st, RS0, sv)'
    st,pr,r,w=ch[i]
    return 'Equal.trans(Cr.Cir.State, R.Regs.with(%s, sv), R.Regs.with(%s, sv), sw0, up.wr_sv_set(%s, %s, %s, sv), %s)'%(st,pr,pr,r,w,go(i+1))
  return go(0)
C3=[('S3','S2','6n','bits'),('S2','S1','5n','w'),('S1','cur0','2n','1')]
CH={
 'z':[('S5','S4','4n','lun'),('S4','S3','3n','lwn')]+C3,
 's':[('S5','S4','5n','pw'),('S4','S3','3n','lwc')]+C3,
}
CH['a']=[('S6','S5','4n','Mc.I.wnil()')]+CH['s']
CH['b']=[('S6','S5','4n','ci')]+CH['s']
T=open(sys.argv[2],encoding='utf-8').read()
T=re.sub(r'@@SW:(\w)@@',lambda m:svchain(CH[m.group(1)]),T)
def lk(m):
  pre,k,ind=m.group(1),m.group(2),m.group(3)
  return '\n'.join('%s+%s%s = %s'%(' '*int(ind),pre,a,chain(a,CH[k])) for a in ['next','fixed','out','outn','stat','cells'])
T=re.sub(r'@@LK:(\w+):(\w):(\d+)@@',lk,T)
i=s.index('# the word arm (tag 19)')
j=s.index('# the u32 arm',i) if '# the u32 arm' in s[i:] else None
# replace only the old word case def
k=s.index('def up.tot_word_case(',i)
e=s.index('\n\n',s.index('?TODO',k))+2
s=s[:i]+T+s[e:]
open(p,'w',encoding='utf-8',newline='\n').write(s)
print('ok')
