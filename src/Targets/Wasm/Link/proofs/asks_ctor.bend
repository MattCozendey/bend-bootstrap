# Link: what a test of a constructor says
# =======================================
#
# The parts of the code (Ct), put together, are what Native says of the word: whether it
# is a constructor of the label k.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./ops_view.bend as Vw

# Tests of the label
# ------------------

def ctor.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.zero()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{Nt.Name.zero()}, v, y), v => Bool.or(Ct.Is(Nt.Special.zero{}, v), Ct.Lab(v, Nt.Name.zero())), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def ctor.succ(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.succ()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{Nt.Name.succ()}, v, y), v => Bool.or(Ct.Is(Nt.Special.succ{}, v), Ct.Lab(v, Nt.Name.succ())), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def ctor.wnil(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wnil()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wnil()}, v, y), v => Bool.or(Ct.Is(Nt.Special.wnil{}, v), Ct.Lab(v, Pg.Program.name.wnil())), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def ctor.wcon(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wcon()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{Pg.Program.name.wcon()}, v, y), v => Bool.or(Ct.Is(Nt.Special.wcon{}, v), Ct.Lab(v, Pg.Program.name.wcon())), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def ctor.u32(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.ctor{Nt.Name.u32()}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{Nt.Name.u32()}, v, y), v => Bool.or(Ct.Is(Nt.Special.u32{}, v), Ct.Lab(v, Nt.Name.u32())), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, _ => Vw.Same{{==}},
    Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})

def none(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.ctor{j}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Lab(x, j) == b : Bool}:
  Vw.says(x, v => Nt.Test.run(Nt.Test.ctor{j}, v, y), v => Ct.Lab(v, j), b, v => Re.Ok(n, v), o, e,
    _ => _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}}, _ => _ => _ => Vw.Same{{==}},
    _ => _ => _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}}, Vw.Same{{==}},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.zero(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), False{}, Sp.not.zero(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.zero(), j), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.succ(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), False{}, Sp.not.succ(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.succ(), j), b, e))},
    Vw.Then{o => +e => Equal.trans(Bool, False{}, Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{}, Sp.not.wnil(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), j), b, e))},
    _ => _ => _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{}, Sp.not.wcon(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), j), b, e))},
    _ => Vw.Then{o => +e => Equal.trans(Bool, False{}, Sd.Name.is_eq(Nt.Name.u32(), j), b, Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), False{}, Sp.not.u32(j, s)), K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.u32(), j), b, e))},
    _ => Vw.Same{{==}}, _ => Vw.Same{{==}}, Vw.Same{{==}}, _ => _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}},
    _ => Vw.Mute{{==}}, _ => _ => Vw.Mute{{==}}, _ => _ => _ => _ => Vw.Same{{==}})
