# li: a linear equation, as a call of Li.eq. An expression is a name (its text), a number, or a pair (a sum)
def li(l,r,hyps=()):
    vs=[]
    def walk(e):
        if isinstance(e,tuple): walk(e[0]); walk(e[1])
        elif not isinstance(e,int) and e not in vs: vs.append(e)
    for a,b,_ in hyps: walk(a); walk(b)
    walk(l); walk(r)
    def E(e):
        if isinstance(e,tuple): return f"Li.E.a{{{E(e[0])}, {E(e[1])}}}"
        if isinstance(e,int): return f"Li.E.k{{{e}n}}"
        return f"Li.E.v{{{vs.index(e)}n}}"
    ps='Unit{}'
    for _,_,p in reversed(hyps): ps=f"Tuple{{{p}, {ps}}}"
    hs='['+', '.join(f"Li.Two{{{E(a)}, {E(b)}}}" for a,b,_ in hyps)+']' if hyps else 'Nil{}'
    return f"Li.eq([{', '.join(vs)}], {hs}, {E(l)}, {E(r)}, {ps}, {{==}}, {{==}})"
def tx(e):
    return f"Nat.add({tx(e[0])}, {tx(e[1])})" if isinstance(e,tuple) else f"{e}n" if isinstance(e,int) else e
def su(*x):
    r=x[-1]
    for y in reversed(x[:-1]): r=(y,r)
    return r
