import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../impl.bend as St
import ../intern.bend as In
import ../book.bend as Bo

# A trial of the store, for a module of our backend: trial.ts builds the input and runs it.
#
# Input (5 or 9 bytes):
#   bytes 0..3: n (U32, little-endian) = number of defs (n >= 200)
#   byte  4   : phase (0..6, cumulative):
#     0 = generate n defs
#     1 = + Store.open
#     2 = + 100 mixed edits (25 before, 25 keep, 25 end, 15 remove, 5 open_hole, 5 close_hole)
#     3 = + 20 inserts at one place (before d_{n/2})
#     4 = + holes open_hole calls (default 2,000 when 5-byte input)
#     5 = + Store.mark_now + 1,000 temporary defs
#     6 = + Store.drop_temp + re-intern first temp def + full checks
#   bytes 5..8 (optional): holes (U32, little-endian; default 2000)
#
# Output (64 bytes = 16 x U32, little-endian):
#   0: status (1 = ok, 0 = fail)
#   1: phase
#   2: n
#   3: mark_names
#   4: mark_terms
#   5: mark_defs
#   6: final_names
#   7: final_terms
#   8: final_defs
#   9: final_books
#  10: b0_count
#  11: bmix_count
#  12: bren_count
#  13: bhol_count
#  14: holes_open_len
#  15: check_bits (bits 0..8: open, mix, ren, hol, tmp, b0_has_rem, bmix_no_rem, re_same_id, head_ok)

type GenSt is Type:
  GenSt{i: U32, acc: List<&2, Bk.Def>}

type EditSt is Type:
  EditSt{st: St.Store, bid: St.BookId, k: U32, n: U32, step: U32, ok: Bool}

type TempSt is Type:
  TempSt{st: St.Store, k: U32, first_id: U32, ok: Bool}

type Stats is Type:
  Stats{st: St.Store, nc: U32, tc: U32, dc: U32, bc: U32}

type InputCfg is Data:
  InputCfg{n: U32, phase: U32, holes: U32}

# Binary I/O helpers
# ------------------

def read_byte(xs: List<&2, Word(8n)>) -> U32 & List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      (0, Nil{})
    case Con{b, rest}:
      (Sd.Byte.to_u32(b), rest)

def parse_h3(p: U32 & List<&2, Word(8n)>, n: U32, phase: U32, h0: U32, h1: U32, h2: U32) -> InputCfg:
  (h3, _) = p
  holes = U32.or(h0, U32.or(U32.shln(h1, 8n), U32.or(U32.shln(h2, 16n), U32.shln(h3, 24n))))
  InputCfg{n, phase, holes}

def parse_h2(p: U32 & List<&2, Word(8n)>, n: U32, phase: U32, h0: U32, h1: U32) -> InputCfg:
  (h2, r) = p
  parse_h3(read_byte(r), n, phase, h0, h1, h2)

def parse_h1(p: U32 & List<&2, Word(8n)>, n: U32, phase: U32, h0: U32) -> InputCfg:
  (h1, r) = p
  parse_h2(read_byte(r), n, phase, h0, h1)

def parse_holes(xs: List<&2, Word(8n)>, n: U32, phase: U32) -> InputCfg:
  match xs:
    case Nil{}:
      InputCfg{n, phase, 2000}
    case Con{b, r}:
      parse_h1(read_byte(r), n, phase, Sd.Byte.to_u32(b))

def parse_s4(p: U32 & List<&2, Word(8n)>, b0: U32, b1: U32, b2: U32, b3: U32) -> InputCfg:
  (phase, rest) = p
  n = U32.or(b0, U32.or(U32.shln(b1, 8n), U32.or(U32.shln(b2, 16n), U32.shln(b3, 24n))))
  parse_holes(rest, n, phase)

def parse_s3(p: U32 & List<&2, Word(8n)>, b0: U32, b1: U32, b2: U32) -> InputCfg:
  (b3, r4) = p
  parse_s4(read_byte(r4), b0, b1, b2, b3)

def parse_s2(p: U32 & List<&2, Word(8n)>, b0: U32, b1: U32) -> InputCfg:
  (b2, r3) = p
  parse_s3(read_byte(r3), b0, b1, b2)

def parse_s1(p: U32 & List<&2, Word(8n)>, b0: U32) -> InputCfg:
  (b1, r2) = p
  parse_s2(read_byte(r2), b0, b1)

def parse_s0(p: U32 & List<&2, Word(8n)>) -> InputCfg:
  (b0, r1) = p
  parse_s1(read_byte(r1), b0)

def parse_input(xs: List<&2, Word(8n)>) -> InputCfg:
  parse_s0(read_byte(xs))

def put_u32(+x: U32, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{
    Sd.Byte.from_u32(x),
    Con{
      Sd.Byte.from_u32(U32.shrn(x, 8n)),
      Con{
        Sd.Byte.from_u32(U32.shrn(x, 16n)),
        Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), rest}
      }
    }
  }

def encode_out(
  status: U32,
  phase: U32,
  n: U32,
  nm: U32,
  tm: U32,
  dm: U32,
  nc: U32,
  tc: U32,
  dc: U32,
  bc: U32,
  c0: U32,
  cm: U32,
  cr: U32,
  ch: U32,
  oh: U32,
  bits: U32
) -> List<&2, Word(8n)>:
  put_u32(
    status,
    put_u32(
      phase,
      put_u32(
        n,
        put_u32(
          nm,
          put_u32(
            tm,
            put_u32(
              dm,
              put_u32(
                nc,
                put_u32(
                  tc,
                  put_u32(
                    dc,
                    put_u32(
                      bc,
                      put_u32(
                        c0,
                        put_u32(
                          cm,
                          put_u32(
                            cr,
                            put_u32(ch, put_u32(oh, put_u32(bits, Nil{})))
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
  )

def bit_if(b: Bool, v: U32) -> U32:
  match b:
    case True{}:
      v
    case False{}:
      0

# Def generation
# --------------

def make_name(tag: U32, +i: U32) -> List<&2, Word(8n)>:
  b0 = Sd.Byte.from_u32(tag)
  b1 = Sd.Byte.from_u32(U32.shrn(i, 16n))
  b2 = Sd.Byte.from_u32(U32.shrn(i, 8n))
  b3 = Sd.Byte.from_u32(i)
  Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}

def make_def.body(zero: Bool, tag: U32, +i: U32, opq: Bool) -> Bk.Def:
  match zero:
    case True{}:
      Bk.Def{
        make_name(tag, i),
        Bk.Term.Typ{Bk.Term.Var{0n}},
        Bk.Term.Typ{Bk.Term.Var{0n}},
        opq
      }
    case False{}:
      +p = U32.sub(i, 1)
      Bk.Def{
        make_name(tag, i),
        Bk.Term.All{Bk.Quan.Q2{}, Bk.Term.Typ{Bk.Term.Var{0n}}, Bk.Term.Ref{make_name(100, p)}},
        Bk.Term.Lam{Bk.Quan.Q2{}, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Ref{make_name(100, p)}, Bk.Term.Var{0n}}},
        opq
      }

def make_def(tag: U32, +i: U32) -> Bk.Def:
  make_def.body(U32.is_zero(i), tag, i, False{})

def make_def_opq(tag: U32, +i: U32) -> Bk.Def:
  make_def.body(U32.is_zero(i), tag, i, True{})

def gen_step(s: GenSt) -> Either<&1, &1, GenSt, GenSt>:
  match s:
    case GenSt{i, acc}:
      +p = U32.sub(i, 1)
      Inl{GenSt{p, Con{make_def(100, p), acc}}}

def gen_defs.out(s: GenSt) -> List<&2, Bk.Def>:
  match s:
    case GenSt{_, acc}:
      acc

def gen_defs(+n: U32) -> List<&2, Bk.Def>:
  gen_defs.out(In.Loop.u32(~GenSt, ~gen_step, n, GenSt{n, Nil{}}))

def head_tag_byte(k: List<&2, Word(8n)>) -> U32:
  match k:
    case Nil{}:
      0
    case Con{b, _}:
      Sd.Byte.to_u32(b)

def defs_head_ok(xs: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Bk.Def{k, _, _, _}, _}:
      U32.is_eq(head_tag_byte(k), 100)

# Phase loops
# -----------

def pick_mixed.s5(lt: Bool, k: U32) -> St.Edit:
  match lt:
    case True{}:
      St.Edit.open_hole{make_name(100, U32.sub(k, 90))}
    case False{}:
      St.Edit.close_hole{make_name(100, U32.sub(k, 95))}

def pick_mixed.s4(lt: Bool, +k: U32, n: U32) -> St.Edit:
  match lt:
    case True{}:
      St.Edit.remove{make_name(100, U32.sub(n, U32.inc(U32.sub(k, 75))))}
    case False{}:
      pick_mixed.s5(U32.is_lt(k, 95), k)

def pick_mixed.s3(lt: Bool, +k: U32, n: U32) -> St.Edit:
  match lt:
    case True{}:
      St.Edit.put{make_def(102, U32.inc(U32.sub(k, 50))), St.Place.end{}}
    case False{}:
      pick_mixed.s4(U32.is_lt(k, 90), k, n)

def pick_mixed.s2(lt: Bool, +k: U32, n: U32, step: U32) -> St.Edit:
  match lt:
    case True{}:
      St.Edit.put{make_def_opq(100, U32.mul(U32.sub(k, 25), step)), St.Place.keep{}}
    case False{}:
      pick_mixed.s3(U32.is_lt(k, 75), k, n)

def pick_mixed.s1(lt: Bool, +k: U32, n: U32, step: U32) -> St.Edit:
  match lt:
    case True{}:
      St.Edit.put{
        make_def(101, U32.inc(k)),
        St.Place.before{make_name(100, U32.mul(U32.inc(k), step))}
      }
    case False{}:
      pick_mixed.s2(U32.is_lt(k, 50), k, n, step)

def pick_mixed(+k: U32, n: U32, step: U32) -> St.Edit:
  pick_mixed.s1(U32.is_lt(k, 25), k, n, step)

def edit_out(k: U32, n: U32, step: U32, res: St.Opened) -> Either<&1, &1, EditSt, EditSt>:
  match res:
    case St.Opened.full{st}:
      Inr{EditSt{st, St.BookId{0}, k, n, step, False{}}}
    case St.Opened.ok{st, b}:
      Inl{EditSt{st, b, U32.inc(k), n, step, True{}}}

def mixed_step(s: EditSt) -> Either<&1, &1, EditSt, EditSt>:
  match s:
    case EditSt{st, b, +k, +n, +step, _}:
      edit_out(k, n, step, Bo.Store.edit(st, b, pick_mixed(k, n, step)))

def renum_step(s: EditSt) -> Either<&1, &1, EditSt, EditSt>:
  match s:
    case EditSt{st, b, +k, +n, step, _}:
      edit_out(
        k,
        n,
        step,
        Bo.Store.edit(
          st,
          b,
          St.Edit.put{make_def(103, U32.inc(k)), St.Place.before{make_name(100, U32.shr(n))}}
        )
      )

def hole_step(s: EditSt) -> Either<&1, &1, EditSt, EditSt>:
  match s:
    case EditSt{st, b, +k, n, step, _}:
      edit_out(k, n, step, Bo.Store.edit(st, b, St.Edit.open_hole{make_name(100, k)}))

def pick_first(is_zero: Bool, cur: U32, id: U32) -> U32:
  match is_zero:
    case True{}:
      id
    case False{}:
      cur

def temp_out(+k: U32, first_id: U32, out: In.IdOut) -> Either<&1, &1, TempSt, TempSt>:
  match out:
    case In.IdOut{st, None{}}:
      Inr{TempSt{st, k, first_id, False{}}}
    case In.IdOut{st, Some{id}}:
      Inl{TempSt{st, U32.inc(k), pick_first(U32.is_zero(k), first_id, id), True{}}}

def temp_step(s: TempSt) -> Either<&1, &1, TempSt, TempSt>:
  match s:
    case TempSt{st, +k, first_id, _}:
      temp_out(k, first_id, In.Store.intern_def(st, make_def(104, U32.inc(k))))

# Inspection helpers
# ------------------

def maybe_unit_count(v: Maybe<&2, Unit>) -> U32:
  match v:
    case None{}:
      0
    case Some{_}:
      1

def slots_count(m: St.Slots<Unit>) -> U32:
  match m:
    case St.Slots.empty{}:
      0
    case St.Slots.node{v, a, b, c, d}:
      U32.add(
        maybe_unit_count(v),
        U32.add(slots_count(a), U32.add(slots_count(b), U32.add(slots_count(c), slots_count(d))))
      )

def book_count_of(got: Maybe<&2, St.Book>) -> U32:
  match got:
    case None{}:
      0
    case Some{St.Book{_, _, c, _}}:
      c

def book_open_len(got: Maybe<&2, St.Book>) -> U32:
  match got:
    case None{}:
      0
    case Some{St.Book{_, _, _, op}}:
      slots_count(op)

def is_some_entry(got: Maybe<&2, St.BookEntry>) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{_}:
      True{}

def has_entry(got: Maybe<&2, St.Book>, nid: U32) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{bk}:
      is_some_entry(Bo.Book.get(bk, nid))

def store_stats(st: St.Store) -> Stats:
  match st:
    case St.Store{
      nb, +nc, nf,
      lr, lc, lf,
      tr, +tc, tf,
      nt,
      dr, +dc, df,
      bs, +bc,
      an, ac,
      mk
    }:
      Stats{
        St.Store{nb, nc, nf, lr, lc, lf, tr, tc, tf, nt, dr, dc, df, bs, bc, an, ac, mk},
        nc, tc, dc, bc
      }

# Final phase 6 checks
# --------------------

def chk_s7(
  p: St.Store & Maybe<&2, St.Book>,
  nid_rem: U32,
  in0: Bool,
  c0: U32, cm: U32, cr: U32, ch: U32, oh: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (_, got_mb) = p
  inm = has_entry(got_mb, nid_rem)
  bits = U32.or(
    1,
    U32.or(
      bit_if(ok_mix, 2),
      U32.or(
        bit_if(ok_ren, 4),
        U32.or(
          bit_if(ok_hol, 8),
          U32.or(
            bit_if(ok_tmp, 16),
            U32.or(
              bit_if(in0, 32),
              U32.or(
                bit_if(Bool.not(inm), 64),
                U32.or(bit_if(same_re, 128), 256)
              )
            )
          )
        )
      )
    )
  )
  encode_out(1, phase, n, nm, tm, dm, nc2, tc2, dc2, bc2, c0, cm, cr, ch, oh, bits)

def chk_s6(
  p: St.Store & Maybe<&2, St.Book>,
  b_mix: St.BookId,
  +nid_rem: U32,
  c0: U32, cm: U32, cr: U32, ch: U32, oh: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (st7, got0b) = p
  chk_s7(
    Bo.Store.get_book(st7, b_mix),
    nid_rem, has_entry(got0b, nid_rem),
    c0, cm, cr, ch, oh, nc2, tc2, dc2, bc2, nm, tm, dm,
    same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
  )

def chk_s5(
  out: In.IdOut,
  b0: St.BookId,
  b_mix: St.BookId,
  c0: U32, cm: U32, cr: U32, ch: U32, oh: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match out:
    case In.IdOut{_, None{}}:
      encode_out(0, phase, n, nm, tm, dm, nc2, tc2, dc2, bc2, c0, cm, cr, ch, oh, 0)
    case In.IdOut{st6, Some{nid_rem}}:
      chk_s6(
        Bo.Store.get_book(st6, b0),
        b_mix, nid_rem, c0, cm, cr, ch, oh, nc2, tc2, dc2, bc2, nm, tm, dm,
        same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
      )

def chk_s4(
  p: St.Store & Maybe<&2, St.Book>,
  b0: St.BookId,
  b_mix: St.BookId,
  c0: U32, cm: U32, cr: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  +n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (st5, +got_h) = p
  chk_s5(
    In.Store.find_name(st5, make_name(100, U32.sub(n, 1))),
    b0, b_mix, c0, cm, cr, book_count_of(got_h), book_open_len(got_h),
    nc2, tc2, dc2, bc2, nm, tm, dm,
    same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
  )

def chk_s3(
  p: St.Store & Maybe<&2, St.Book>,
  b0: St.BookId,
  b_mix: St.BookId,
  b_hol: St.BookId,
  c0: U32, cm: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (st4, got_r) = p
  chk_s4(
    Bo.Store.get_book(st4, b_hol),
    b0, b_mix, c0, cm, book_count_of(got_r),
    nc2, tc2, dc2, bc2, nm, tm, dm,
    same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
  )

def chk_s2(
  p: St.Store & Maybe<&2, St.Book>,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  c0: U32,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (st3, got_m) = p
  chk_s3(
    Bo.Store.get_book(st3, b_ren),
    b0, b_mix, b_hol, c0, book_count_of(got_m),
    nc2, tc2, dc2, bc2, nm, tm, dm,
    same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
  )

def chk_s1(
  p: St.Store & Maybe<&2, St.Book>,
  b0: St.BookId,
  +b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  nc2: U32, tc2: U32, dc2: U32, bc2: U32,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  (st2, got0) = p
  chk_s2(
    Bo.Store.get_book(st2, b_mix),
    b0, b_mix, b_ren, b_hol, book_count_of(got0),
    nc2, tc2, dc2, bc2, nm, tm, dm,
    same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
  )

def chk_s0(
  s: Stats,
  +b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  nm: U32, tm: U32, dm: U32,
  same_re: Bool, ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match s:
    case Stats{st1, nc2, tc2, dc2, bc2}:
      chk_s1(
        Bo.Store.get_book(st1, b0),
        b0, b_mix, b_ren, b_hol, nc2, tc2, dc2, bc2, nm, tm, dm,
        same_re, ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
      )

def after_re(
  out: In.IdOut,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  first_id: U32,
  ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  nm: U32, tm: U32, dm: U32,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match out:
    case In.IdOut{_, None{}}:
      encode_out(0, phase, n, nm, tm, dm, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    case In.IdOut{st, Some{re_id}}:
      chk_s0(
        store_stats(st),
        b0, b_mix, b_ren, b_hol, nm, tm, dm,
        U32.is_eq(first_id, re_id), ok_mix, ok_ren, ok_hol, ok_tmp, n, phase
      )

# Intermediate phase outputs (stopping cleanly at phase 1..5)
# -----------------------------------------------------------

def emit_stats(s: Stats, n: U32, phase: U32, c0: U32, cm: U32, cr: U32, ch: U32, oh: U32, bits: U32) -> List<&2, Word(8n)>:
  match s:
    case Stats{_, +nc, +tc, +dc, bc}:
      encode_out(1, phase, n, nc, tc, dc, nc, tc, dc, bc, c0, cm, cr, ch, oh, bits)

def stop_p5(s: Stats, n: U32, phase: U32, nm: U32, tm: U32, dm: U32, bits: U32) -> List<&2, Word(8n)>:
  match s:
    case Stats{_, nc, tc, dc, bc}:
      encode_out(1, phase, n, nm, tm, dm, nc, tc, dc, bc, 0, 0, 0, 0, 0, bits)

def stop_p4_got(p: St.Store & Maybe<&2, St.Book>, n: U32, phase: U32, bits: U32) -> List<&2, Word(8n)>:
  (st, +got) = p
  emit_stats(store_stats(st), n, phase, 0, 0, 0, book_count_of(got), book_open_len(got), bits)

def stop_p3_got(p: St.Store & Maybe<&2, St.Book>, n: U32, phase: U32, bits: U32) -> List<&2, Word(8n)>:
  (st, got) = p
  emit_stats(store_stats(st), n, phase, 0, 0, book_count_of(got), 0, 0, bits)

def stop_p2_got(p: St.Store & Maybe<&2, St.Book>, n: U32, phase: U32, bits: U32) -> List<&2, Word(8n)>:
  (st, got) = p
  emit_stats(store_stats(st), n, phase, 0, book_count_of(got), 0, 0, 0, bits)

def stop_p1_got(p: St.Store & Maybe<&2, St.Book>, n: U32, phase: U32) -> List<&2, Word(8n)>:
  (st, got) = p
  emit_stats(store_stats(st), n, phase, book_count_of(got), 0, 0, 0, 0, 257)

# Phase pipeline (0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6)
# ------------------------------------------------

def after_temp.branch(
  stop: Bool,
  st_t: St.Store,
  first_id: U32,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  ok_mix: Bool, ok_ren: Bool, ok_hol: Bool, ok_tmp: Bool,
  nm: U32, tm: U32, dm: U32,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      bits = U32.or(257, U32.or(bit_if(ok_mix, 2), U32.or(bit_if(ok_ren, 4), U32.or(bit_if(ok_hol, 8), bit_if(ok_tmp, 16)))))
      stop_p5(store_stats(st_t), n, phase, nm, tm, dm, bits)
    case False{}:
      st_d = In.Store.drop_temp(st_t)
      after_re(
        In.Store.intern_def(st_d, make_def(104, 1)),
        b0, b_mix, b_ren, b_hol, first_id,
        ok_mix, ok_ren, ok_hol, ok_tmp, nm, tm, dm, n, phase
      )

def after_temp(
  ts: TempSt,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  ok_mix: Bool, ok_ren: Bool, ok_hol: Bool,
  nm: U32, tm: U32, dm: U32,
  n: U32, +phase: U32
) -> List<&2, Word(8n)>:
  match ts:
    case TempSt{st_t, _, first_id, ok_tmp}:
      after_temp.branch(
        U32.is_le(phase, 5),
        st_t, first_id, b0, b_mix, b_ren, b_hol,
        ok_mix, ok_ren, ok_hol, ok_tmp, nm, tm, dm, n, phase
      )

def after_mark(
  s: Stats,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  ok_mix: Bool, ok_ren: Bool, ok_hol: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match s:
    case Stats{st_m, nm, tm, dm, _}:
      after_temp(
        In.Loop.u32(~TempSt, ~temp_step, 1000, TempSt{st_m, 0, 0, True{}}),
        b0, b_mix, b_ren, b_hol, ok_mix, ok_ren, ok_hol, nm, tm, dm, n, phase
      )

def after_holes.branch(
  stop: Bool,
  st3: St.Store,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  b_hol: St.BookId,
  ok_mix: Bool, ok_ren: Bool, ok_hol: Bool,
  n: U32, phase: U32
) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      bits = U32.or(257, U32.or(bit_if(ok_mix, 2), U32.or(bit_if(ok_ren, 4), bit_if(ok_hol, 8))))
      stop_p4_got(Bo.Store.get_book(st3, b_hol), n, phase, bits)
    case False{}:
      after_mark(
        store_stats(In.Store.mark_now(st3)),
        b0, b_mix, b_ren, b_hol, ok_mix, ok_ren, ok_hol, n, phase
      )

def after_holes_res(
  es: EditSt,
  b0: St.BookId,
  b_mix: St.BookId,
  b_ren: St.BookId,
  ok_mix: Bool, ok_ren: Bool,
  n: U32, +phase: U32
) -> List<&2, Word(8n)>:
  match es:
    case EditSt{st3, b_hol, _, _, _, ok_hol}:
      after_holes.branch(
        U32.is_le(phase, 4),
        st3, b0, b_mix, b_ren, b_hol, ok_mix, ok_ren, ok_hol, n, phase
      )

def after_renum.branch(
  stop: Bool,
  st2: St.Store,
  b0: St.BookId,
  b_mix: St.BookId,
  +b_ren: St.BookId,
  ok_mix: Bool, ok_ren: Bool,
  +n: U32, step: U32, phase: U32, holes: U32
) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      bits = U32.or(257, U32.or(bit_if(ok_mix, 2), bit_if(ok_ren, 4)))
      stop_p3_got(Bo.Store.get_book(st2, b_ren), n, phase, bits)
    case False{}:
      after_holes_res(
        In.Loop.u32(~EditSt, ~hole_step, holes, EditSt{st2, b_ren, 0, n, step, True{}}),
        b0, b_mix, b_ren, ok_mix, ok_ren, n, phase
      )

def after_renum_res(
  es: EditSt,
  b0: St.BookId,
  b_mix: St.BookId,
  ok_mix: Bool,
  +phase: U32,
  holes: U32
) -> List<&2, Word(8n)>:
  match es:
    case EditSt{st2, b_ren, _, n, step, ok_ren}:
      after_renum.branch(
        U32.is_le(phase, 3),
        st2, b0, b_mix, b_ren, ok_mix, ok_ren, n, step, phase, holes
      )

def after_mixed.branch(
  stop: Bool,
  st1: St.Store,
  b0: St.BookId,
  +b_mix: St.BookId,
  ok_mix: Bool,
  n: U32, step: U32, phase: U32, holes: U32
) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      bits = U32.or(257, bit_if(ok_mix, 2))
      stop_p2_got(Bo.Store.get_book(st1, b_mix), n, phase, bits)
    case False{}:
      after_renum_res(
        In.Loop.u32(~EditSt, ~renum_step, 20, EditSt{st1, b_mix, 0, n, step, True{}}),
        b0, b_mix, ok_mix, phase, holes
      )

def after_mixed_res(es: EditSt, b0: St.BookId, +phase: U32, holes: U32) -> List<&2, Word(8n)>:
  match es:
    case EditSt{st1, b_mix, _, n, step, ok_mix}:
      after_mixed.branch(U32.is_le(phase, 2), st1, b0, b_mix, ok_mix, n, step, phase, holes)

def after_open.branch(
  stop: Bool,
  st0: St.Store,
  +b0: St.BookId,
  +n: U32,
  phase: U32,
  holes: U32
) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      stop_p1_got(Bo.Store.get_book(st0, b0), n, phase)
    case False{}:
      step = U32.max(1, U32.div(n, 32))
      after_mixed_res(
        In.Loop.u32(~EditSt, ~mixed_step, 100, EditSt{st0, b0, 0, n, step, True{}}),
        b0,
        phase,
        holes
      )

def after_open(res: St.Opened, n: U32, +phase: U32, holes: U32) -> List<&2, Word(8n)>:
  match res:
    case St.Opened.full{_}:
      encode_out(0, phase, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    case St.Opened.ok{st0, b0}:
      after_open.branch(U32.is_le(phase, 1), st0, b0, n, phase, holes)

def run_phase0(stop: Bool, defs: List<&2, Bk.Def>, n: U32, phase: U32, holes: U32) -> List<&2, Word(8n)>:
  match stop:
    case True{}:
      encode_out(1, phase, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bit_if(defs_head_ok(defs), 256))
    case False{}:
      after_open(Bo.Store.open(In.Store.empty(), S.Instance{defs, Nil{}}), n, phase, holes)

def run_cfg(cfg: InputCfg) -> List<&2, Word(8n)>:
  match cfg:
    case InputCfg{+n, +phase, holes}:
      run_phase0(U32.is_zero(phase), gen_defs(n), n, phase, holes)

def main(input: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  run_cfg(parse_input(input))
