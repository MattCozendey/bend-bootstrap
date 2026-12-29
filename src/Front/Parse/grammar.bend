import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S
import ./tokens.bend as K
import ./flat.bend as F
import ./parse.bend as U
import ../../Shared/tree.bend as Tr
import ../../Shared/wire.bend as Wi

# The grammar
# ===========

# What is read at a place
type Job is Data:
  # a term, with operators that bind at least as tight as l
  Job.term{l: U32}
  Job.lead{l: U.Lead, at: U32}
  Job.word{w: U.Wd, k: U32, at: U32}
  # the number with the digits d
  Job.num{d: K.Digits}
  # what goes on after the term t
  Job.ops{t: T.Term, l: U32}
  Job.next{x: K.Next, t: T.Term, l: U32}
  # t op b. gl: no space is before the operator
  Job.infix{act: K.Act, t: T.Term, b: T.Term, gl: Bool}
  # terms up to the text c
  Job.args{c: String}
  # up to n arguments with ~
  Job.tilde{n: Nat}
  Job.all{ex: Bool}
  Job.arms{}
  # what is between parentheses, after the first one
  Job.group{}
  # the statements of a do block on m, whose arguments are ts, at the column col
  Job.do{m: U32, ts: T.Term, col: U32}
  Job.bind{m: U32, ts: T.Term, col: U32, t: T.Term, ty: Bool}
  Job.body{col: U32}
  # a body as a term
  Job.block{}
  # terms up to a ":"
  Job.terms{}
  # the cases of n patterns, at the column c or after it
  Job.rows{c: U32, n: Nat}
  # the names of a let, after the first one
  Job.names{neg: Bool}
  # the statement that starts with the terms ts
  Job.stmt{ts: T.Term, neg: Bool, col: U32, at: U32, start: U32}
  Job.typed{ts: T.Term, neg: Bool, col: U32, at: U32, start: U32, ty: Maybe<&2, T.Term>}
  # n terms
  Job.values{n: Nat}
  # the rest of a let of the terms ts at vs. many: each must be a name
  Job.let{ts: T.Term, vs: T.Term, neg: Bool, col: U32, many: Bool}

def Names.all(ts: T.Term) -> Bool:
  match ts:
    case T.Arg{T.Nam{_, _, _, _, _}, r}:
      Names.all(r)
    case T.Arg{_, _}:
      False{}
    case _:
      True{}

def Term.first(ts: T.Term) -> T.Term:
  match ts:
    case T.Arg{t, _}:
      t
    case t:
      t

def Case.at(c: X.Cur, col: U32) -> Bool:
  U32.is_ge(X.Cur.col(c), col)

# whether the text of an operator that only heads a type is here
def Cur.is_type_op(+c: X.Cur) -> Bool:
  Bool.or(X.Cur.has(c, "->"), Bool.or(
    Bool.and(X.Cur.has(c, "&"), Bool.not(Bool.or(X.Cur.has(c, "&&"), X.Cur.has(c, "&|")))),
    Bool.and(X.Cur.has(c, "|"), Bool.not(Bool.or(X.Cur.has(c, "||"), X.Cur.has(c, "|&"))))))

# the names k and the rest of the tokens are checked by the ones that call it
def P.sub(+t: String, why: String) -> S.P(Unit):
  do S.P<Unit>:
    hit : Bool <- S.P.take(t)
    S.P.need(hit, why)

def Keyword.if(hit: Bool, rest: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

# whether k is one of ks, whose size is n
def Keyword.go(ks: +List<String>, +k: X.Bytes, +n: Nat) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+s, r}:
      Keyword.if(Bool.and(Nat.is_eq(X.Text.len(s), n), X.Bytes.starts(s, k)), u => Keyword.go(r, k, n))

def Keyword.any(ks: +List<String>, +k: X.Bytes) -> Bool:
  Keyword.go(ks, k, List.length(&2, Word(8n), k))

def Keyword.is(k: X.Bytes) -> Bool:
  Keyword.any(["def", "type", "law", "match", "case", "do", "return", "for", "exs", "where", "is", X.Text.import(),
    "Type", "Data", "Kind", "Quant"], k)

# whether another name of a let is here
def Names.more(+c: X.Cur, neg: Bool, k: X.Bytes) -> Bool:
  Bool.and(Bool.not(X.Cur.nl(c)), Bool.and(Bool.or(X.Code.is_head(X.Cur.peek(c)), Bool.and(Bool.not(neg), X.Cur.has(c, "+"))),
    Bool.not(Keyword.is(k))))

def Term.is_ref(t: T.Term) -> Bool:
  match t:
    case T.Ref{_}:
      True{}
    case _:
      False{}

# whether t can name the constructor of an arm
def Term.is_arm(+t: T.Term) -> Bool:
  Bool.or(U.Term.is_name(t), Term.is_ref(t))

def List.term(xs: T.Term, +con: U32, +nil: U32) -> T.Term:
  match xs:
    case T.Arg{x, r}:
      T.Ctr{con, T.Term.args2(x, List.term(r, con, nil))}
    case _:
      T.Ctr{nil, T.End{}}

def Type.head(t: T.Term) -> S.P(U32):
  match t:
    case T.Nam{k, _, _, _, _}:
      S.P.reso(k, False{})
    case T.Ref{k}:
      S.P.reso(k, False{})
    case _:
      S.P.fail(U32, "a datatype before <..> (a comparison takes parentheses here)")

def P.none() -> S.P(T.Term):
  S.P.pure(T.Term, T.End{})

def Parse.go(n: Nat, j: Job) -> S.P(T.Term):
  match n j:
    case 0n _:
      S.P.fail(T.Term, "a smaller term")
    case 1n++p Job.term{l}:
      do S.P<T.Term>:
        S.P.skip
        at : U32 <- S.P.at
        c : U32 <- S.P.peek
        t : T.Term <- Parse.go(p, Job.lead{U.Lead.of(c), at})
        Parse.go(p, Job.ops{t, l})

    # Heads
    # -----
    case 1n+p Job.lead{U.Lead.name{}, at}:
      do S.P<T.Term>:
        +k : U32 <- S.P.lexeme
        Parse.go(p, Job.word{U.Wd.of(k), k, at})
    case 1n+p Job.lead{U.Lead.num{}, _}:
      do S.P<T.Term>:
        c : X.Cur <- S.P.cur
        Parse.go(p, Job.num{K.Digits.read(1000000n, c, Nil{})})
    case 1n+p Job.lead{U.Lead.all{}, _}:
      Parse.go(p, Job.all{False{}})
    case 1n+p Job.lead{U.Lead.amp{}, _}:
      do S.P<T.Term>:
        +c : X.Cur <- S.P.cur
        S.P.if(T.Term, X.Cur.has(c, "&0"), u => S.P.bind(Unit, T.Term, S.P.step(2n), u => S.P.pure(T.Term, T.Qan{Bk.Quan.Q0{}})),
          u => S.P.if(T.Term, X.Cur.has(c, "&1"), u => S.P.bind(Unit, T.Term, S.P.step(2n), u => S.P.pure(T.Term, T.Qan{Bk.Quan.Q1{}})),
            u => S.P.if(T.Term, X.Cur.has(c, "&2"), u => S.P.bind(Unit, T.Term, S.P.step(2n), u => S.P.pure(T.Term, T.Qan{Bk.Quan.Q2{}})),
              u => Parse.go(p, Job.all{True{}}))))
    case 1n+p Job.lead{U.Lead.plus{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        t : T.Term <- Parse.go(p, Job.term{12})
        U.P.plus(t)
    case 1n+p Job.lead{U.Lead.mat{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        S.P.eat("{")
        Parse.go(p, Job.arms{})
    case 1n++p Job.lead{U.Lead.rwt{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        +e : T.Term <- Parse.go(p, Job.term{0})
        S.P.skip
        +named : Bool <- S.P.take("@")
        S.P.need(Bool.or(Bool.not(named), U.Term.is_name(e)), "a name before @ (%e@E : P)")
        +k : U32 = Bool.pick(U32, named, Maybe.default(&2, U32, U.Term.name(e), X.K.none), X.K.none)
        d : T.Term <- S.P.if(T.Term, named, u => Parse.go(p, Job.term{0}), u => S.P.pure(T.Term, e))
        S.P.eat(":")
        sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
        +i : U32 <- S.P.fresh
        S.P.push(X.K.any, i)
        j : U32 <- S.P.open(k)
        P : T.Term <- Parse.go(p, Job.term{0})
        S.P.rescope(sc)
        S.P.skip
        semi : Bool <- S.P.take(";")
        f : T.Term <- Parse.go(p, Job.block{})
        return T.Rwt{d, T.Lam{Bk.Quan.Q1{}, i, T.Nul{}, T.Lam{Bk.Quan.Q1{}, j, T.Nul{}, P}}, f}
    case 1n++p Job.lead{U.Lead.brace{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        S.P.skip
        rfl : Bool <- S.P.take("==")
        S.P.if(T.Term, rfl, u => S.P.bind(Unit, T.Term, S.P.eat("}"), u => S.P.pure(T.Term, T.Rfl{})), u => do S.P<T.Term>:
          +a : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          +ne : Bool <- S.P.take("!=")
          eq : Bool <- S.P.if(Bool, ne, u => S.P.pure(Bool, True{}), u => S.P.take("=="))
          S.P.if(T.Term, eq,
            u => do S.P<T.Term>:
              b : T.Term <- Parse.go(p, Job.term{0})
              S.P.eat(":")
              X : T.Term <- Parse.go(p, Job.term{0})
              S.P.eat("}")
              +t : T.Term = T.Eql{a, b, X}
              S.P.if(T.Term, ne, u => do S.P<T.Term>:
                i : U32 <- S.P.fresh
                k : U32 <- S.P.own(X.K.Empty, False{})
                return T.All{Bk.Quan.Q1{}, i, t, T.Nul{}, T.Ref{k}}, u => S.P.pure(T.Term, t)),
            u => do S.P<T.Term>:
              S.P.eat(":")
              X : T.Term <- Parse.go(p, Job.term{0})
              S.P.eat("}")
              return T.Ann{a, X}))
    case 1n+p Job.lead{U.Lead.paren{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        Parse.go(p, Job.group{})
    case 1n++p Job.lead{U.Lead.brack{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        S.P.skip
        nil : Bool <- S.P.has("]")
        +xs : T.Term <- S.P.if(T.Term, nil, u => P.none, u => S.P.bind(T.Term, T.Term, Parse.go(p, Job.term{0}), x => S.P.pure(T.Term, T.Term.args1(x))))
        S.P.skip
        arr : Bool <- S.P.if(Bool, U.Term.is_end(xs), u => S.P.pure(Bool, False{}), u => S.P.take(":"))
        S.P.if(T.Term, arr, u => do S.P<T.Term>:
          +X : T.Term <- Parse.go(p, Job.term{12})
          S.P.skip
          +cnt : Bool <- S.P.take("*")
          S.P.if(Unit, cnt, u => S.P.pure(Unit, Unit{}), u => S.P.eat("^"))
          +m : T.Term <- Parse.go(p, Job.term{0})
          S.P.eat("]")
          x : T.Term <- U.P.ns(Term.first(xs), U.Term.head_name(X))
          d : T.Term <- S.P.if(T.Term, cnt, u => U.P.depth(m), u => S.P.pure(T.Term, m))
          k : U32 <- S.P.own(X.K.arr_new, False{})
          return U.Term.call(k, T.Arg{X, T.Term.args2(d, x)}), u => do S.P<T.Term>:
          sep : Bool <- S.P.take(",")
          ys : T.Term <- Parse.go(p, Job.args{"]"})
          con : U32 <- S.P.own(X.K.Con, True{})
          nil : U32 <- S.P.own(X.K.Nil, True{})
          return List.term(T.Term.cat(xs, ys), con, nil))
    case 1n+_ Job.lead{U.Lead.chr{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        c : U32 <- K.Char.read
        P.sub("'", "a closing '")
        return T.Ctr{X.K.Chr, T.Term.args1(T.Wrd{X.K.U32, c})}
    case 1n+_ Job.lead{U.Lead.str{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        cs : +List<U32> <- K.Char.text(100000000n, Nil{})
        return K.Text.term(cs)
    case 1n+_ Job.lead{U.Lead.hole{}, _}:
      do S.P<T.Term>:
        S.P.step(1n)
        todo : Bool <- S.P.word("TODO")
        S.P.need(Bool.not(todo), "a body in the place of ?TODO")
        k : U32 <- S.P.name
        return T.Hol{}
    case 1n+_ Job.lead{U.Lead.none{}, _}:
      S.P.fail(T.Term, "a term")

    # Words
    # -----
    case 1n+_ Job.word{U.Wd.type{}, _, _}:
      S.P.pure(T.Term, T.Typ{T.Qan{Bk.Quan.Q1{}}})
    case 1n+_ Job.word{U.Wd.data{}, _, _}:
      S.P.pure(T.Term, T.Typ{T.Qan{Bk.Quan.Q2{}}})
    case 1n+_ Job.word{U.Wd.quant{}, _, _}:
      S.P.pure(T.Term, T.Qnt{})
    case 1n+p Job.word{U.Wd.kind{}, _, _}:
      do S.P<T.Term>:
        S.P.eat("(")
        g : T.Term <- Parse.go(p, Job.term{0})
        S.P.eat(")")
        return T.Typ{g}
    case 1n++p Job.word{U.Wd.do{}, _, _}:
      do S.P<T.Term>:
        +m : U32 <- S.P.name
        S.P.skip
        P.sub("<", "< (a do block is written do M<..>:)")
        xs : T.Term <- Parse.go(p, Job.args{">"})
        q : U32 <- S.P.reso(m, False{})
        ts : T.Term <- U.P.fill(q, xs)
        S.P.eat(":")
        S.P.skip
        col : U32 <- S.P.col
        Parse.go(p, Job.do{m, ts, col})
    case 1n+_ Job.word{U.Wd.bad{}, _, _}:
      S.P.fail(T.Term, "a term (a keyword cannot head one)")
    case 1n+p Job.word{U.Wd.name{}, +k, +at}:
      do S.P<T.Term>:
        ctr : Bool <- S.P.take("{")
        S.P.if(T.Term, ctr, u => do S.P<T.Term>:
          xs : T.Term <- Parse.go(p, Job.args{"}"})
          q : U32 <- S.P.reso(k, True{})
          return T.Ctr{q, xs}, u => U.P.var(k, at))

    # Numbers
    # -------
    case 1n+p Job.num{K.Digits{+ds, +c}}:
      +a = X.Cur.next(c)
      S.P.if(T.Term, X.Cur.has(c, "n"),
        u => do S.P<T.Term>:
          S.P.move(a)
          +v : U32 <- U.P.value(K.Num.value(ds, 0))
          more : Bool <- S.P.take("+")
          S.P.if(T.Term, more, u => S.P.bind(T.Term, T.Term, Parse.go(p, Job.term{0}), t => U.Nat.plus(v, t)), u => do S.P<T.Term>:
            S.P.need(Bool.not(X.Code.is_name(X.Cur.peek(a))), "a Nat literal")
            return T.Num{v}),
        u => S.P.if(T.Term, Bool.and(X.Cur.has(c, "."), X.Code.is_digit(X.Cur.peek(a))),
          u => K.Float.read(ds, K.Digits.read(1000000n, a, Nil{})),
          u => do S.P<T.Term>:
            S.P.move(c)
            S.P.need(Bool.not(X.Code.is_name(X.Cur.peek(c))), "a number (12 is a U32, 12n is a Nat)")
            v : U32 <- U.P.value(K.Num.value(ds, 0))
            return T.Wrd{X.K.U32, v}))

    # Operators
    # ---------
    case 1n+p Job.ops{t, +l}:
      do S.P<T.Term>:
        S.P.skip
        c : X.Cur <- S.P.cur
        Parse.go(p, Job.next{K.Next.of(c, l), t, l})
    case 1n+_ Job.next{K.Next.stop{}, t, _}:
      S.P.pure(T.Term, t)
    case 1n++p Job.next{K.Next.call{}, t, l}:
      +f = U.Term.callee(t)
      do S.P<T.Term>:
        S.P.step(1n)
        x : Nat <- U.P.templates(f)
        xs : T.Term <- Parse.go(p, Job.tilde{x})
        ys : T.Term <- Parse.go(p, Job.args{")"})
        Parse.go(p, Job.ops{T.Term.apps(T.Term.cat(xs, ys), f), l})
    case 1n+p Job.next{K.Next.bang{}, t, l}:
      +f = U.Term.callee(t)
      do S.P<T.Term>:
        S.P.need(Term.is_ref(f), "a def before !")
        S.P.step(1n)
        Parse.go(p, Job.ops{f, l})
    case 1n++p Job.next{K.Next.index{}, +t, l}:
      do S.P<T.Term>:
        S.P.step(1n)
        x : T.Term <- Parse.go(p, Job.term{0})
        S.P.eat("]")
        +w : U32 <- S.P.own(X.K.U32, False{})
        +i : T.Term <- U.P.ns(x, Some{w})
        S.P.skip
        nl : X.Cur <- S.P.cur
        set : Bool <- S.P.if(Bool, X.Cur.nl(nl), u => S.P.pure(Bool, False{}), u => S.P.take("<-"))
        r : T.Term <- S.P.if(T.Term, set, u => do S.P<T.Term>:
          v : T.Term <- Parse.go(p, Job.term{2})
          k : U32 <- S.P.own(X.K.arr_set, False{})
          return U.Term.call(k, T.Arg{T.Ref{w}, T.Arg{t, T.Term.args2(i, v)}}), u => do S.P<T.Term>:
          k : U32 <- S.P.own(X.K.arr_get, False{})
          return U.Term.call(k, T.Arg{T.Ref{w}, T.Term.args2(t, i)}))
        Parse.go(p, Job.ops{r, l})
    case 1n++p Job.next{K.Next.lam{}, t, l}:
      do S.P<T.Term>:
        S.P.step(2n)
        sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
        b : U.Bin <- U.P.bind(t)
        f : T.Term <- Parse.go(p, Job.block{})
        S.P.rescope(sc)
        Parse.go(p, Job.ops{U.Bin.lam(b, f), l})
    case 1n++p Job.next{K.Next.infix{n, +prc, right, act}, t, l}:
      do S.P<T.Term>:
        c : X.Cur <- S.P.cur
        S.P.step(n)
        b : T.Term <- Parse.go(p, Job.term{Bool.pick(U32, right, prc, U32.add(prc, 1))})
        S.P.skip
        r : T.Term <- Parse.go(p, Job.infix{act, t, b, Bool.not(X.Cur.sp(c))})
        Parse.go(p, Job.ops{r, l})
    case 1n+_ Job.infix{K.Act.arrow{}, a, b, _}:
      do S.P<T.Term>:
        i : U32 <- S.P.fresh
        return T.All{Bk.Quan.Q1{}, i, a, T.Nul{}, b}
    case 1n+_ Job.infix{K.Act.min{}, a, b, _}:
      S.P.pure(T.Term, T.Min{a, b})
    case 1n+_ Job.infix{K.Act.ctr{k}, a, b, _}:
      do S.P<T.Term>:
        q : U32 <- S.P.own(k, True{})
        return T.Ctr{q, T.Term.args2(a, b)}
    case 1n+_ Job.infix{K.Act.name{k}, a, b, _}:
      do S.P<T.Term>:
        q : U32 <- S.P.own(k, False{})
        return U.Term.call(q, T.Term.args2(a, b))
    case 1n+_ Job.infix{K.Act.type{k}, a, b, _}:
      S.P.pure(T.Term, U.Term.call(k, T.Term.args2(a, b)))
    case 1n+p Job.infix{K.Act.less{}, +a, +b, gl}:
      do S.P<T.Term>:
        +c : X.Cur <- S.P.cur
        S.P.need(Bool.not(Bool.and(gl, Cur.is_type_op(c))), "> or , (a compound type argument takes parentheses)")
        S.P.if(T.Term, Bool.or(X.Cur.has(c, ">"), X.Cur.has(c, ",")), u => do S.P<T.Term>:
          sep : Bool <- S.P.take(",")
          +d : U32 <- Type.head(a)
          r : T.Term <- Parse.go(p, Job.args{">"})
          xs : T.Term <- U.P.fill(d, T.Arg{b, r})
          return T.Adt{d, xs, Nil{}}, u => S.P.pure(T.Term, U.Term.call(X.K.is_lt, T.Term.args2(a, b))))
    case 1n+_ Job.infix{K.Act.none{}, _, _, _}:
      S.P.fail(T.Term, "an operator")

    # Lists
    # -----
    case 1n++p Job.args{+c}:
      do S.P<T.Term>:
        S.P.skip
        end : Bool <- S.P.take(c)
        S.P.if(T.Term, end, u => P.none, u => do S.P<T.Term>:
          x : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          sep : Bool <- S.P.take(",")
          r : T.Term <- Parse.go(p, Job.args{c})
          return T.Arg{x, r})
    case 1n+_ Job.tilde{0n}:
      P.none
    case 1n++p Job.tilde{1n+x}:
      do S.P<T.Term>:
        S.P.skip
        hit : Bool <- S.P.take("~")
        S.P.if(T.Term, hit, u => do S.P<T.Term>:
          t : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          sep : Bool <- S.P.take(",")
          r : T.Term <- Parse.go(p, Job.tilde{x})
          return T.Arg{t, r}, u => P.none)
    case 1n++p Job.all{+ex}:
      do S.P<T.Term>:
        S.P.step(1n)
        q : Bk.Quan <- S.P.if(Bk.Quan, ex, u => S.P.pure(Bk.Quan, Bk.Quan.Q1{}), u => U.P.quan)
        k : U32 <- S.P.name
        S.P.eat(":")
        +A : T.Term <- Parse.go(p, Job.term{1})
        S.P.eat("->")
        sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
        +i : U32 <- S.P.open(k)
        +B : T.Term <- Parse.go(p, Job.term{0})
        S.P.rescope(sc)
        S.P.if(T.Term, ex, u => do S.P<T.Term>:
          e : U32 <- S.P.own(X.K.Exists, False{})
          return U.Term.call(e, T.Term.args2(A, T.Lam{Bk.Quan.Q1{}, i, T.Nul{}, B})), u => S.P.pure(T.Term, T.All{q, i, A, T.Nul{}, B}))
    case 1n++p Job.arms{}:
      do S.P<T.Term>:
        S.P.skip
        end : Bool <- S.P.take("}")
        S.P.if(T.Term, end, u => S.P.pure(T.Term, T.Efq{}), u => do S.P<T.Term>:
          +t : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          arm : Bool <- S.P.if(Bool, Term.is_arm(t), u => S.P.take(":"), u => S.P.pure(Bool, False{}))
          S.P.if(T.Term, arm, u => do S.P<T.Term>:
            h : T.Term <- Parse.go(p, Job.term{0})
            c : U32 <- S.P.reso(Maybe.default(&2, U32, U.Term.name(t), X.K.none), True{})
            S.P.skip
            semi : Bool <- S.P.take(";")
            m : T.Term <- Parse.go(p, Job.arms{})
            return T.Mat{c, h, m}, u => do S.P<T.Term>:
            semi : Bool <- S.P.take(";")
            S.P.eat("}")
            return t))
    case 1n++p Job.group{}:
      do S.P<T.Term>:
        S.P.skip
        col : U32 <- S.P.col
        +b : T.Term <- Parse.go(p, Job.body{U32.sub(col, 1)})
        S.P.skip
        tup : Bool <- S.P.if(Bool, U.Term.is_body(b), u => S.P.pure(Bool, False{}), u => S.P.take(","))
        S.P.if(T.Term, tup, u => do S.P<T.Term>:
          r : T.Term <- Parse.go(p, Job.group{})
          k : U32 <- S.P.own(X.K.Tuple, True{})
          return T.Ctr{k, T.Term.args2(b, r)}, u => do S.P<T.Term>:
          +t : T.Term <- F.Flat.body(b, T.End{})
          typed : Bool <- S.P.take(":")
          r : T.Term <- S.P.if(T.Term, typed, u => do S.P<T.Term>:
            h : T.Term <- Parse.go(p, Job.term{0})
            U.P.ns(t, U.Term.head_name(h)), u => S.P.pure(T.Term, t))
          S.P.eat(")")
          return r)

    # Do blocks
    # ---------
    case 1n++p Job.do{+m, +ts, col}:
      do S.P<T.Term>:
        ret : Bool <- S.P.word("return")
        S.P.if(T.Term, ret, u => do S.P<T.Term>:
          e : T.Term <- Parse.go(p, Job.term{0})
          U.P.do_end
          U.Do.call(m, X.Bytes.of(".pure"), T.Term.cat(ts, T.Term.args1(e))), u => do S.P<T.Term>:
          +t : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          ty : Bool <- S.P.if(Bool, U.Term.is_name(t), u => S.P.take(":"), u => S.P.pure(Bool, False{}))
          Parse.go(p, Job.bind{m, ts, col, t, ty}))
    case 1n++p Job.bind{+m, +ts, +col, +t, +ty}:
      do S.P<T.Term>:
        step : Bool <- S.P.if(Bool, ty, u => S.P.pure(Bool, False{}), u => U.P.more(col))
        +st : Bool = step
        at : U32 <- S.P.at
        +A : T.Term <- S.P.if(T.Term, ty, u => Parse.go(p, Job.term{1}), u => S.P.if(T.Term, st, u => U.P.var(X.K.Unit, at), u => S.P.pure(T.Term, t)))
        S.P.skip
        c : X.Cur <- S.P.cur
        +let : Bool <- S.P.if(Bool, Bool.and(ty, U.Cur.has_let(c)), u => S.P.take("="), u => S.P.pure(Bool, False{}))
        run : Bool <- S.P.if(Bool, Bool.or(st, let), u => S.P.pure(Bool, True{}), u => S.P.take("<-"))
        +go : Bool = run
        S.P.need(Bool.or(go, Bool.not(ty)), "<- or =")
        S.P.if(T.Term, go, u => do S.P<T.Term>:
          +v : T.Term <- S.P.if(T.Term, st, u => S.P.pure(T.Term, t), u => Parse.go(p, Job.term{0}))
          S.P.skip
          semi : Bool <- S.P.take(";")
          sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
          +x : U.Bin <- U.P.bind(Bool.pick(T.Term, ty, t, T.Nam{X.K.any, 0, False{}, False{}, 0}))
          +f : T.Term <- Parse.go(p, Job.do{m, ts, col})
          S.P.rescope(sc)
          S.P.if(T.Term, let, u => S.P.pure(T.Term, U.Bin.let(x, T.Ann{v, A}, f)),
            u => U.Do.call(m, X.Bytes.of(".bind"), T.Term.cat(U.Do.args(ts, A), T.Term.args2(v, U.Bin.lam(x, f))))), u => do S.P<T.Term>:
          U.P.do_end
          M : T.Term <- U.Do.type(m, ts)
          return T.Ann{t, M})

    # Bodies
    # ------
    case 1n+p Job.block{}:
      do S.P<T.Term>:
        S.P.skip
        col : U32 <- S.P.col
        b : T.Term <- Parse.go(p, Job.body{U32.sub(col, 1)})
        F.Flat.body(b, T.End{})
    case 1n++p Job.terms{}:
      do S.P<T.Term>:
        +x : T.Term <- Parse.go(p, Job.term{0})
        S.P.skip
        end : Bool <- S.P.take(":")
        S.P.if(T.Term, end, u => S.P.pure(T.Term, T.Term.args1(x)), u => do S.P<T.Term>:
          sep : Bool <- S.P.take(",")
          r : T.Term <- Parse.go(p, Job.terms{})
          return T.Arg{x, r})
    case 1n++p Job.rows{+c, +m}:
      do S.P<T.Term>:
        case_ : Bool <- S.P.has_word("case")
        +cur : X.Cur <- S.P.cur
        S.P.if(T.Term, Bool.and(case_, Case.at(cur, c)), u => do S.P<T.Term>:
          S.P.step(4n)
          qs : T.Term <- Parse.go(p, Job.terms{})
          +ps : T.Term = qs
          S.P.need(Nat.is_eq(T.Term.len(ps), m), "one pattern for each thing that is matched")
          sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
          ys : T.Term <- U.P.patt(ps)
          f : T.Term <- Parse.go(p, Job.body{X.Cur.col(cur)})
          S.P.rescope(sc)
          rs : T.Term <- Parse.go(p, Job.rows{c, m})
          return T.Row{ys, f, rs}, u => P.none)
    case 1n++p Job.body{+col}:
      do S.P<T.Term>:
        S.P.skip
        +at : U32 <- S.P.at
        +start : U32 <- S.P.col
        mat : Bool <- S.P.word("match")
        S.P.if(T.Term, mat, u => do S.P<T.Term>:
          +es : T.Term <- Parse.go(p, Job.terms{})
          S.P.skip
          +c : U32 <- S.P.col
          rs : T.Term <- S.P.if(T.Term, U32.is_gt(c, col), u => Parse.go(p, Job.rows{c, T.Term.len(es)}), u => P.none)
          return T.Mtc{es, rs}, u => do S.P<T.Term>:
          +neg : Bool <- S.P.take("-")
          t : T.Term <- S.P.if(T.Term, neg, u => S.P.bind(U32, T.Term, S.P.name, k => S.P.pure(T.Term, T.Nam{k, 0, False{}, False{}, at})), u => Parse.go(p, Job.term{0}))
          ts : T.Term <- Parse.go(p, Job.names{neg})
          Parse.go(p, Job.stmt{T.Arg{t, ts}, neg, col, at, start}))
    case 1n++p Job.names{+neg}:
      do S.P<T.Term>:
        S.P.skip
        +c : X.Cur <- S.P.cur
        S.P.if(T.Term, Names.more(c, neg, X.Bytes.name(X.Cur.bs(c))), u => do S.P<T.Term>:
          t : T.Term <- Parse.go(p, Job.term{0})
          r : T.Term <- Parse.go(p, Job.names{neg})
          return T.Arg{t, r}, u => P.none)
    # one term, and then maybe its type and an =
    case 1n++p Job.stmt{+ts, +neg, +col, +at, +start}:
      do S.P<T.Term>:
        +c : X.Cur <- S.P.cur
        old : Bool <- S.P.marked(X.Cur.at(c))
        ty : Bool <- S.P.if(Bool, Bool.and(Nat.is_eq(T.Term.len(ts), 1n), Bool.not(old)), u => S.P.take(":"), u => S.P.pure(Bool, False{}))
        S.P.if(T.Term, ty, u => do S.P<T.Term>:
          X : T.Term <- Parse.go(p, Job.term{0})
          S.P.skip
          let : Bool <- S.P.has("=")
          S.P.if(T.Term, let, u => Parse.go(p, Job.typed{ts, neg, col, at, start, Some{X}}), u => do S.P<T.Term>:
            S.P.back(c)
            Parse.go(p, Job.typed{ts, neg, col, at, start, None{}})), u => Parse.go(p, Job.typed{ts, neg, col, at, start, None{}}))
    case 1n++p Job.typed{+ts, +neg, +col, at, start, Some{X}}:
      do S.P<T.Term>:
        S.P.eat("=")
        v : T.Term <- Parse.go(p, Job.term{0})
        Parse.go(p, Job.let{ts, T.Term.args1(T.Ann{v, X}), neg, col, True{}})
    case 1n++p Job.typed{+ts, +neg, +col, +at, +start, None{}}:
      do S.P<T.Term>:
        +c : X.Cur <- S.P.cur
        +one : Bool = Nat.is_eq(T.Term.len(ts), 1n)
        S.P.if(T.Term, Bool.or(neg, Bool.or(Bool.not(one), U.Cur.has_let(c))), u => do S.P<T.Term>:
          S.P.eat("=")
          vs : T.Term <- Parse.go(p, Job.values{T.Term.len(ts)})
          Parse.go(p, Job.let{ts, vs, neg, col, Bool.not(one)}), u => do S.P<T.Term>:
          k : U32 <- S.P.own(X.K.arr_set, False{})
          more : Bool <- U.P.more(start)
          +w : Maybe<&2, T.Term> = Wi.If(~Maybe<&2, T.Term>, more, u => U.Write.array(Term.first(ts), k, at), u => None{})
          S.P.if(T.Term, Maybe.is_some(&2, T.Term, w),
            u => Parse.go(p, Job.let{T.Term.args1(Maybe.default(&2, T.Term, w, T.End{})), ts, neg, col, False{}}),
            u => S.P.pure(T.Term, Term.first(ts))))
    case 1n+_ Job.values{0n}:
      P.none
    case 1n++p Job.values{1n+m}:
      do S.P<T.Term>:
        v : T.Term <- Parse.go(p, Job.term{0})
        r : T.Term <- Parse.go(p, Job.values{m})
        return T.Arg{v, r}
    case 1n+p Job.let{+ts, vs, neg, col, many}:
      do S.P<T.Term>:
        S.P.skip
        semi : Bool <- S.P.take(";")
        S.P.need(Bool.or(Bool.not(many), Names.all(ts)), "a name (a let of many, or with a type, binds names)")
        sc : Tr.Tree<Maybe<&2, U32>> <- S.P.scope
        ks : T.Term <- U.P.patt(ts)
        f : T.Term <- Parse.go(p, Job.body{col})
        S.P.rescope(sc)
        return T.Loc{ks, Bool.pick(Bk.Quan, neg, Bk.Quan.Q0{}, Bk.Quan.Q1{}), vs, f}

def P.term() -> S.P(T.Term):
  Parse.go(1000000000n, Job.term{0})

def P.body() -> S.P(T.Term):
  Parse.go(1000000000n, Job.body{0})

def P.block() -> S.P(T.Term):
  Parse.go(1000000000n, Job.block{})
