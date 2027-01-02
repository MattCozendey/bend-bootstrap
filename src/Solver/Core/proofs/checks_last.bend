import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ../../../Shared/proofs/split.bend as By

# When a question is settled, it is proven, or there is a run that is the last one for it
# =======================================================================================

def Names() -> Data:
  Go.Names()

type Among<-f: V.Failed, -fs: Go.Fs()> is Data:
  Among.here{rest: Go.Fs(), e: {fs == Con{f, rest} : Go.Fs()}}
  Among.next{x: V.Failed, rest: Go.Fs(), e: {fs == Con{x, rest} : Go.Fs()}, m: Among<f, rest>}

def Failed.why(f: V.Failed) -> List<&2, V.Why>:
  match f:
    case V.Failed{_, why, _}:
      why

def Failed.sure(f: V.Failed) -> Bool:
  match f:
    case V.Failed{_, _, sure}:
      sure

def Job.fit(j: V.Job) -> Bool:
  match j:
    case V.Job{_, _, _, _, _, fit}:
      fit

# why the core has nothing more to say: it had the largest sizes, or it heard of each def, and gave up at none that the
# question rests on
type Ends<-f: V.Failed, -c: V.Part> is Data:
  Ends.large{le: Go.Le(2n, V.Failed.step(f))}
  Ends.whole{
    eo: {V.Part.is_empty(V.Job.old(V.Failed.j(f))) == True{} : Bool}, es: {Bool.or(Failed.sure(f), Job.fit(V.Failed.j(f))) == True{} : Bool},
    en: {V.Whys.gave_up(Failed.why(f), V.Part.s(c)) == False{} : Bool}, ns: {V.Job.stays(V.Failed.j(f)) == False{} : Bool}}

type Last<-fs: Go.Fs(), -ks: Names(), -c: V.Part, -open: Names()> is Data:
  Last{f: V.Failed, m: Among<f, fs>, hs: {V.Job.serves(V.Failed.j(f), ks, c, open) == True{} : Bool}, kind: Ends<f, c>}

def last_next(+x: V.Failed, +rest: Go.Fs(), -ks: Names(), -c: V.Part, -open: Names(), l: Last<rest, ks, c, open>) -> Last<Con{x, rest}, ks, c, open>:
  match l:
    case Last{f, m, hs, kind}:
      Last{f, Among.next{x, rest, {==}, m}, hs, kind}

type Side<-a: Bool, -b: Bool> is Data:
  Side.l{h: {a == True{} : Bool}}
  Side.r{h: {b == True{} : Bool}}

def or_of(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}) -> Side<a, b>:
  match a:
    case True{}:
      Side.l{{==}}
    case False{}:
      Side.r{h}

def side(-G: Type, -a: Bool, -b: Bool, s: Side<a, b>, l: @+h: {a == True{} : Bool} -> G, r: @+h: {b == True{} : Bool} -> G) -> G:
  match s:
    case Side.l{+h}:
      l(h)
    case Side.r{+h}:
      r(h)

def both(-G: Type, -A: Data, -B: Data, x: Sp.And<A, B>, k: A -> B -> G) -> G:
  match x:
    case Sp.And{a, b}:
      k(a, b)

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, h)
    case False{}:
      {==}

# A step of three
# ---------------

def max_or(a: Nat, b: Nat, k: Nat, h: Go.Le(k, Nat.max(a, b))) -> Side<Nat.is_le(k, a), Nat.is_le(k, b)>:
  match a b k:
    case 0n b k:
      Side.r{h}
    case 1n+a 0n k:
      Side.l{h}
    case 1n+a 1n+b 0n:
      Side.l{{==}}
    case 1n+a 1n+b 1n+k:
      max_or(a, b, k, h)

def step_last(fs: Go.Fs(), +ks: Names(), +c: V.Part, +open: Names(), h: Go.Le(3n, V.Fails.step(fs, ks, c, open))) -> Last<fs, ks, c, open>:
  match fs:
    case Nil{}:
      K.ff(Last<fs, ks, c, open>, h)
    case Con{+f, +rest}:
      side(Last<fs, ks, c, open>, Nat.is_le(3n, Go.One(f, ks, c, open)), Nat.is_le(3n, V.Fails.step(rest, ks, c, open)), max_or(Go.One(f, ks, c, open), V.Fails.step(rest, ks, c, open), 3n, h),
        +a => (both(Last<fs, ks, c, open>, {V.Job.serves(V.Failed.j(f), ks, c, open) == True{} : Bool}, Go.Le(2n, V.Failed.step(f)), By.bool(V.Job.serves(V.Failed.j(f), ks, c, open), b2 => @h2: Go.Le(3n, V.Nat.if(b2, 1n+V.Failed.step(f), 0n)) -> Sp.And<{b2 == True{} : Bool}, Go.Le(2n, V.Failed.step(f))>, h2 => Sp.And{{==}, h2}, h2 => K.ff(Sp.And<{False{} == True{} : Bool}, Go.Le(2n, V.Failed.step(f))>, h2))(a), hs => le => Last{f, Among.here{rest, {==}}, hs, Ends.large{le}})),
        +b => (last_next(f, rest, ks, c, open, step_last(rest, ks, c, open, b))))

# The last one of the runs
# ------------------------

type One<-f: V.Failed, -ks: Names(), -c: V.Part, -open: Names()> is Data:
  One{hs: {V.Job.serves(V.Failed.j(f), ks, c, open) == True{} : Bool}, kind: Ends<f, c>}

def last_one(+f: V.Failed, +rest: Go.Fs(), -ks: Names(), -c: V.Part, -open: Names(), o: One<f, ks, c, open>) -> Last<Con{f, rest}, ks, c, open>:
  match o:
    case One{hs, kind}:
      Last{f, Among.here{rest, {==}}, hs, kind}

def are_last(fs: Go.Fs(), +ks: Names(), +c: V.Part, +open: Names(), +hm: {V.Part.meets(c, open) == False{} : Bool}, h: {V.Fails.are_last(fs, ks, c, open) == True{} : Bool}) -> Last<fs, ks, c, open>:
  match fs:
    case Nil{}:
      K.ff(Last<fs, ks, c, open>, h)
    case Con{+f, +rest}:
      side(Last<fs, ks, c, open>, V.Failed.is_last(f, ks, c, open), V.Fails.are_last(rest, ks, c, open), or_of(V.Failed.is_last(f, ks, c, open), V.Fails.are_last(rest, ks, c, open), h),
        +a => (last_one(f, rest, ks, c, open, {\{V.Failed: \{V.Job: +asked => +p => +old => +step => +choices => +fit => +why => +sure => h3 => (+f2 = {V.Failed{V.Job{asked, p, old, step, choices, fit}, why, sure} : V.Failed}; +sv = V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open); +gu = V.Whys.gave_up(why, V.Part.s(c)); +st = V.Job.stays(V.Job{asked, p, old, step, choices, fit}); +al = Bool.and(V.Part.is_empty(old), Bool.not(st)); +w = Bool.and(sure, Bool.and(al, Bool.not(gu))); +r = Bool.and(V.Part.meets(c, open), V.Whys.refuse(why, V.Part.s(c))); +h2 = h3; +hs = K.and.l(sv, Bool.or(Nat.is_le(2n, step), Bool.or(w, r)), h2); side(One<f2, ks, c, open>, Nat.is_le(2n, step), Bool.or(w, r), or_of(Nat.is_le(2n, step), Bool.or(w, r), K.and.r(sv, Bool.or(Nat.is_le(2n, step), Bool.or(w, r)), h2)), +a2 => (One{hs, Ends.large{a2}}), +b2 => (side(One<f2, ks, c, open>, w, r, or_of(w, r, b2), +a2 => (One{hs, Ends.whole{K.and.l(V.Part.is_empty(old), Bool.not(st), K.and.l(al, Bool.not(gu), K.and.r(sure, Bool.and(al, Bool.not(gu)), a2))), (%Equal.sym(Bool, sure, True{}, K.and.l(sure, Bool.and(al, Bool.not(gu)), a2)) : {Bool.or(_, fit) == True{} : Bool}; {==}), not_true(gu, K.and.r(al, Bool.not(gu), K.and.r(sure, Bool.and(al, Bool.not(gu)), a2))), not_true(st, K.and.r(V.Part.is_empty(old), Bool.not(st), K.and.l(al, Bool.not(gu), K.and.r(sure, Bool.and(al, Bool.not(gu)), a2))))}}), +a2 => (K.ft(One<f2, ks, c, open>, Equal.trans(Bool, True{}, V.Part.meets(c, open), False{}, Equal.sym(Bool, V.Part.meets(c, open), True{}, K.and.l(V.Part.meets(c, open), V.Whys.refuse(why, V.Part.s(c)), a2)), hm))))))); \{}}; \{}} : @f3: V.Failed -> @h3: {V.Failed.is_last(f3, ks, c, open) == True{} : Bool} -> One<f3, ks, c, open>}(f, a))),
        +b => (last_next(f, rest, ks, c, open, are_last(rest, ks, c, open, hm, b))))

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_left(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def no_give(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, h: {V.Whys.give_up(why) == False{} : Bool}) -> {V.Whys.gave_up(why, s) == False{} : Bool}:
  match why:
    case Nil{}:
      {==}
    case Con{V.Why{_, +k, +b}, +rest}:
      {\{True: \{True: h2 => K.ft({True{} == False{} : Bool}, h2); \{False: h2 => no_give(rest, s, h2); \{}}}; \{False: \{True: h2 => K.ft({V.Whys.gave_up(rest, s) == False{} : Bool}, h2); \{False: h2 => no_give(rest, s, h2); \{}}}; \{}}} : @a2: Bool -> @g2: Bool -> @h2: {Bool.or(g2, V.Whys.give_up(rest)) == False{} : Bool} -> {Bool.or(Bool.and(a2, g2), V.Whys.gave_up(rest, s)) == False{} : Bool}}(Y.Marks.has(k, s), Sl.Letter.gives_up(Sd.Byte.to_u32(b)), h)

def none_of(a: Bool, b: Bool, +g: Bool, h: {Bool.not(Bool.or(Bool.or(Bool.not(a), b), g)) == True{} : Bool}) -> Sp.And<{a == True{} : Bool}, Sp.And<{b == False{} : Bool}, {g == False{} : Bool}>>:
  match a b:
    case True{} False{}:
      Sp.And{{==}, Sp.And{{==}, not_true(g, h)}}
    case True{} True{}:
      K.ff(Sp.And<{a == a : Bool}, Sp.And<{a == False{} : Bool}, {g == False{} : Bool}>>, h)
    case False{} b:
      K.ff(Sp.And<{a == True{} : Bool}, Sp.And<{b == a : Bool}, {g == a : Bool}>>, h)

def one_enough(f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(),
  h: {V.Fails.enough(True{}, [f], ks, False{}) == True{} : Bool}) -> One<f, ks, c, open>:
  match f:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}:
      +none = Bool.not(V.Choices.any(choices))
      +inside = Y.Names.in(ks, V.Part.s(p))
      +st = V.Job.stays(V.Job{asked, p, old, step, choices, fit})
      +big = Bool.not(Bool.or(Bool.or(Bool.not(V.Part.is_empty(old)), st), V.Whys.give_up(why)))
      +a = By.bool(Bool.and(Bool.and(fit, none), Bool.and(inside, big)), a2 => @h2: {Bool.or(a2, False{}) == True{} : Bool} -> {a2 == True{} : Bool}, h2 => {==}, h2 => h2)(h)
      +l = K.and.l(Bool.and(fit, none), Bool.and(inside, big), a)
      +r = K.and.r(Bool.and(fit, none), Bool.and(inside, big), a)
      +any = Bool.or(none, V.Part.meets(c, open))
      both(One<f, ks, c, open>, {V.Part.is_empty(old) == True{} : Bool}, Sp.And<{st == False{} : Bool}, {V.Whys.give_up(why) == False{} : Bool}>, none_of(V.Part.is_empty(old), st, V.Whys.give_up(why), K.and.r(inside, big, r)), eo => sg => both(One<f, ks, c, open>, {st == False{} : Bool}, {V.Whys.give_up(why) == False{} : Bool}, sg, ns => eg => One{or_right(V.Names.same(asked, ks), Bool.and(fit, Bool.and(inside, any)), K.and.i(fit, Bool.and(inside, any), K.and.l(fit, none, l), K.and.i(inside, any, K.and.l(inside, big, r), or_left(none, V.Part.meets(c, open), K.and.r(fit, none, l))))),
            Ends.whole{eo, or_right(sure, fit, K.and.l(fit, none, l)), no_give(why, V.Part.s(c), eg), ns}}))

def enough_last(fs: Go.Fs(), +ks: Names(), +c: V.Part, +open: Names(), h: {V.Fails.enough(True{}, fs, ks, False{}) == True{} : Bool}) -> Last<fs, ks, c, open>:
  match fs:
    case Nil{}:
      K.ff(Last<fs, ks, c, open>, h)
    case Con{+f, +rest}:
      side(Last<fs, ks, c, open>, V.Fails.enough(True{}, [f], ks, False{}), V.Fails.enough(True{}, rest, ks, False{}), or_of(V.Fails.enough(True{}, [f], ks, False{}), V.Fails.enough(True{}, rest, ks, False{}), (%{\{V.Failed: \{V.Job: +asked => +p => +old => +step => +choices => +fit => +why => _ => (+each = Bool.or(Bool.not(V.Part.is_empty(old)), V.Job.stays(V.Job{asked, p, old, step, choices, fit})); By.bool(Bool.and(Bool.and(fit, Bool.or(False{}, Bool.not(V.Choices.any(choices)))), Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(Bool.and(True{}, Bool.or(each, V.Whys.give_up(why)))))), a2 => {Bool.or(a2, V.Fails.enough(True{}, rest, ks, False{})) == Bool.or(Bool.or(a2, False{}), V.Fails.enough(True{}, rest, ks, False{})) : Bool}, {==}, {==})); \{}}; \{}} : @f2: V.Failed -> {V.Fails.enough(True{}, Con{f2, rest}, ks, False{}) == Bool.or(V.Fails.enough(True{}, [f2], ks, False{}), V.Fails.enough(True{}, rest, ks, False{})) : Bool}}(f) : {_ == True{} : Bool}; h)),
        +a => (last_one(f, rest, ks, c, open, one_enough(f, ks, c, open, a))),
        +b => (last_next(f, rest, ks, c, open, enough_last(rest, ks, c, open, b))))

# What a question has at the end
# ------------------------------

type End<-t: V.Tried, -ks: Names(), -open: Names()> is Data:
  End.all{h: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == True{} : Bool}}
  End.clear{h: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == True{} : Bool}}
  End.last{l: Last<V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open>}

def no_want(-G: Type, -w: V.Want, -ws: List<&2, V.Want>, h: {Con{w, ws} == Nil{} : List<&2, V.Want>}) -> G:
  K.ft(G, Equal.cong(List<&2, V.Want>, Bool, x => V.Wants.any(x), Con{w, ws}, Nil{}, h))

def end_of(+t: V.Tried, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: {V.Part.meets(V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}, +nh: {Y.Names.meet(ks, over) == False{} : Bool}, s: Go.Stage<ks, open, over, 3n, t>) -> End<t, ks, open>:
  match s:
    case Go.Stage.done{h}:
      By.bool.of(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), proven => @h2: {V.Want.look(proven, True{}, V.Tried.x(t), V.Tried.fails(t), ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>} -> End<t, ks, open>, ep => h2 => End.all{ep}, ep => h2 => (+fs = V.Tried.fails(t); {\{True: _ => ee2 => h3 => End.last{enough_last(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open, ee2)}; \{False: \{False: ee2 => h3 => no_want(End<t, ks, open>, V.Want{ks, 0n}, Nil{}, h3); \{True: ee2 => h3 => (+fs2 = V.Tried.fails(t); +c = V.Names.part(ks, V.Tried.x(t)); side(End<t, ks, open>, V.Fails.clear(fs2, ks, c), V.Fails.are_last(fs2, ks, c, open), or_of(V.Fails.clear(fs2, ks, c), V.Fails.are_last(fs2, ks, c, open), By.bool(Bool.or(V.Fails.clear(fs2, ks, c), V.Fails.are_last(fs2, ks, c, open)), done => @h22: {V.Want.if(done, ks, V.Fails.step(fs2, ks, c, open), Nil{}) == Nil{} : List<&2, V.Want>} -> {done == True{} : Bool}, h22 => {==}, h22 => no_want({False{} == True{} : Bool}, V.Want{ks, V.Fails.step(fs2, ks, c, open)}, Nil{}, h22))(h3)), +a => (End.clear{a}), +b => (End.last{are_last(fs2, ks, c, open, hm, b)}))); \{}}}; \{}}} : @enough2: Bool -> @near2: Bool -> @ee2: {V.Fails.enough(True{}, V.Tried.fails(t), ks, False{}) == enough2 : Bool} -> @h3: {V.Want.read(enough2, near2, True{}, V.Tried.x(t), V.Tried.fails(t), ks, open, Nil{}) == Nil{} : List<&2, V.Want>} -> End<t, ks, open>}(V.Fails.enough(True{}, fs, ks, False{}), V.Fails.near(fs, ks), {==}, (%nh : {V.Want.read(V.Fails.enough(True{}, fs, ks, _), V.Fails.near(fs, ks), True{}, V.Tried.x(t), fs, ks, open, Nil{}) == Nil{} : List<&2, V.Want>}; h2))))({\{V.Tried: _ => _ => _ => _ => _ => _ => _ => \{Sp.And: _ => b2 => b2; \{}}; \{}} : @t2: V.Tried -> @h4: Go.Settled(ks, open, over, t2) -> {Go.Wanted(True{}, V.Tried.x(t2), V.Tried.parts(t2), V.Tried.ones(t2), V.Tried.fails(t2), ks, open, over) == Nil{} : List<&2, V.Want>}}(t, h))
    case Go.Stage.at{h}:
      End.last{step_last(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open, {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => h5 => h5; \{}} : @t3: V.Tried -> @h5: Go.Kept(3n, ks, open, t3) -> Go.Le(3n, V.Fails.step(V.Tried.fails(t3), ks, V.Names.part(ks, V.Tried.x(t3)), open))}(t, h))}
