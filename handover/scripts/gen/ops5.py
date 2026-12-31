from prove import *
e='e'
E=lambda x,y:a('E',x,y)
def pk(c,x,y): return ite(c,x,y)
F=no(T)
OPS={}
OPS['answer']=Op('answer',{
 'An':lambda j:an(a('An',j),no(E(e,j))),
 'Nr':lambda v,j:an(a('Nr',v,j),no(an(a('F',e,v),E(e,j)))),
 'Qa':lambda v,j:orr(a('Qa',v,j),an(a('F',e,v),E(e,j),no(a('D',v)))),
 'Fs':lambda v,j:orr(a('Fs',v,j),an(a('F',e,v),E(e,j),no(a('D',v)),a('Aws',v,e))),
},[a('O',e),a('An',e),orr(a('Z',e),a('Xs',e),a('Sp',e)),a('T',e,'t0')],consts=('e','t0'))
OPS['stop_new']=Op('stop_new',{
 'N':lambda j,v:an(a('N',j,v),no(E(e,j))),
 'G':lambda j:an(a('G',j),no(E(e,j))),'Nr0':lambda j:an(a('Nr0',j),no(E(e,j))),'Z':lambda j:orr(a('Z',j),E(e,j)),
 'Wk':lambda v,j:an(a('Wk',v,j),no(an(a('N',e,v),E(e,j)))),
},[a('N',e,'w0'),no(an(a('O',e),a('An',e))),orr(a('O',e),a('Xt',e))],{'Xs':lambda j:an(a('Xs',j),no(E(e,j)))})
OPS['stop_at']=Op('stop_at',{
 'A':lambda j,v:an(a('A',j,v),no(E(e,j))),'S':lambda j,v:orr(a('S',j,v),an(E(e,j),a('A',e,v))),
 'G':lambda j:an(a('G',j),no(E(e,j))),'Nr0':lambda j:an(a('Nr0',j),no(E(e,j))),'Sp':lambda j:orr(a('Sp',j),E(e,j)),
 'Qc':lambda v,j:orr(a('Qc',v,j),an(a('A',e,v),E(e,j),no(a('D',v)))),
},[a('A',e,'w0'),no(an(a('O',e),a('An',e)))],{'Xs':lambda j:orr(an(a('Xs',j),no(E(e,j))),a('Pt',e,j))})
OPS['stop_no']=Op('stop_no',{},[no(a('G',e)),no(an(a('O',e),a('An',e)))],{'Xs':lambda j:an(a('Xs',j),no(E(e,j)))})
wo=orr(a('A',e,'out'),a('S',e,'out'))
OPS['free']=Op('free',{
 'N':lambda j,v:an(a('N',j,v),no(E(e,j))),'A':lambda j,v:an(a('A',j,v),no(E(e,j))),'S':lambda j,v:an(a('S',j,v),no(E(e,j))),
 'G':lambda j:an(a('G',j),no(E(e,j))),'Sp':lambda j:an(a('Sp',j),no(E(e,j))),'Nr0':lambda j:an(a('Nr0',j),no(E(e,j))),'Z':lambda j:orr(a('Z',j),E(e,j)),
 'Wk':lambda v,j:an(a('Wk',v,j),no(an(run(e,v),E(e,j)))),
 'Aw':lambda j,i:an(a('Aw',j,i),no(an(a('R',e,j),E(e,i)))),
},[no(a('Z',e)),a('P',e),no(an(a('O','j'),a('U','j',e)))],{'Xt':lambda j:orr(a('Xt',j),E(e,j))})
# closed: the field, the outside calls that it has, near, the ticket, and the list of its parent
OPS['shut']=Op('shut',{
 'O':lambda j:an(a('O',j),no(E(e,j))),
 'Nr':lambda v,j:an(a('Nr',v,j),no(an(a('F',e,v),E(e,j)))),
 'Tk':lambda v,t,j:an(a('Tk',v,t,j),no(an(a('F',e,v),a('T',e,t)))),
 'Pt':lambda k,j:an(a('Pt',k,j),no(an(E(e,j),a('U',e,k)))),
 'Aw':lambda j,i:an(a('Aw',j,i),no(E(e,j))),
},[a('O',e),no(a('Aw',e,'j')),so(an(a('F',e,'v2'),a('Nm','v2',e)),orr(a('Rn','v2'),a('Xo','v2'))),no(a('Xs','j'))],{'Xs':lambda j:orr(a('Xs',j),E(e,j)),'Xt':lambda j:orr(a('Xt',j),E(e,j)),'Xr':lambda j:orr(a('Xr',j),a('R',j,e)),'Xp':lambda j:an(a('Xp',j),no(E(e,j)))})
OPS['tidy']=Op('tidy',{n:(lambda n:(lambda *x:an(a(n,*x),no(E(e,x[0])))))(n) for n in ['P']+OF+['Of','Avok']},[a('P',e),no(a('O',e)),a('Z',e)],{'Xt':lambda j:an(a('Xt',j),no(E(e,j)))})
OPS['tidy_no']=Op('tidy_no',{},[orr(no(a('P',e)),an(a('P',e),orr(a('O',e),no(a('Z',e))))),no(an(a('O',e),a('An',e),no(a('G',e))))],{'Xt':lambda j:an(a('Xt',j),no(E(e,j)))})
OPS['bare']=Op('bare',{'Pt':lambda k,j:an(a('Pt',k,j),no(E(e,k)))},[no(a('Xp','j'))],{'Xp':lambda j:orr(a('Xp',j),a('Pt',e,j))})
if __name__=='__main__':
    import sys
    for o in sys.argv[1:] or OPS:
        for n in CLS:
            r,x=attempt(OPS[o],n)
            if r: 
                if len(x[1])>9: print(o,n,'big',len(x[1]),len(ats(('t',),[])))
            else: print(o,n,'FAILS',r,[' '.join(q) for q in x if q[0]!=''][:60] if r is False else x)
        print(o,'done',flush=True)
