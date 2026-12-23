out=[]
DS='-ds: List<&2, Bk.Def>'
def T(c,args): return 'Bk.Term.%s{%s}'%(c,', '.join(args))
# congruences: (name, ctor, fixed args with types, parts, Ps lemmas)
CG=[('typ','Typ',[],['a'],['typ_q']),('min','Min',[],['a','b'],['min_a','min_b']),
 ('all','All',[('q','Bk.Quan')],['a','b'],['all_A','all_B']),('sig','Sig',[('q','Bk.Quan')],['a','b'],['sig_A','sig_B']),
 ('tup','Tup',[('q','Bk.Quan')],['a','b'],['tup_a','tup_b']),('app','App',[('q','Bk.Quan')],['a','b'],['app_f','app_x']),
 ('prj','Prj',[],['a'],['prj_h']),('mat','Mat',[('k','List<&2, Word(8n)>')],['a','b'],['mat_h','mat_m']),
 ('eql','Eql',[],['a','b','c'],['eql_a','eql_b','eql_T']),('rwt','Rwt',[],['a','b','c'],['rwt_e','rwt_P','rwt_f'])]
out.append('# Congruences\n# -----------\n#\n# Runs of the parts of a term form are a run of the term, and conversions of the parts are a\n# conversion of the term: one pair of lemmas for each term form.\n')
for (n,c,fx,ps,lem) in CG:
    f=[x for x,_ in fx]; k=len(ps)
    sig=', '.join([DS]+['+%s: %s'%(x,t) for x,t in fx]+['+%s: Bk.Term'%p for p in ps]+['+%s2: Bk.Term'%p for p in ps]+['p%s: Th.Pars<ds, %s, %s2>'%(p,p,p) for p in ps])
    def at(i): return T(c,f+[p+'2' for p in ps[:i]]+ps[i:])
    def lm(i):
        oth=f+[p+'2' for p in ps[:i]]+ps[i+1:]
        return 'Ps.%s(%s)'%(lem[i],', '.join(['ds']+oth+[ps[i],ps[i]+'2','p'+ps[i],ps[i],'{==}']))
    body=lm(k-1)
    for i in range(k-2,-1,-1):
        body='P.trans(ds, %s, %s, %s, %s, %s)'%(at(i),at(i+1),at(k),lm(i),body)
    out.append('def pars_%s(%s) -> Th.Pars<ds, %s, %s>:\n  %s\n'%(n,sig,at(0),at(k),body))
    qs=[p+'x' for p in ps]; rs=[p+'y' for p in ps]; ms=[p+'m' for p in ps]
    sig=', '.join([DS]+['+%s: %s'%(x,t) for x,t in fx]+['+%s: Bk.Term'%p for p in qs+rs]+['c%s: Th.Conv<ds, %sx, %sy>'%(p,p,p) for p in ps])
    b=''; ind='  '
    for p in ps:
        b+=ind+'match c%s:\n'%p+ind+'  case Th.Conv{+%sm, p%sx, p%sy}:\n'%(p,p,p); ind+='    '
    b+=ind+'Th.Conv{%s, pars_%s(%s), pars_%s(%s)}'%(T(c,f+ms),n,', '.join(['ds']+f+qs+ms+['p%sx'%p for p in ps]),n,', '.join(['ds']+f+rs+ms+['p%sy'%p for p in ps]))
    out.append('def conv_%s(%s) -> Th.Conv<ds, %s, %s>:\n%s\n'%(n,sig,T(c,f+qs),T(c,f+rs),b))
open('cong.bend','w').write('\n'.join(out))
