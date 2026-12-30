import Base
import ../reach.bend as R

def Cached(h: R.History, r: R.Reach) -> Maybe<&2, R.Snapshot>:
  match h r:
    case R.History.pass{before} R.Reach.never{}:
      Some{R.History.image(before)}
    case _ _:
      None{}

def given(+r: R.Reach, +h: R.History) ->
  {R.Block.give(r, R.Block{R.History.image(h), Cached(h, r)}) ==
    R.Hand{R.History.copy(r, h), R.Block{R.History.image(h), Cached(R.History.pass{h}, r)}} : R.Hand}:
  match r h:
    case R.Reach.never{} R.History.start{_}:
      {==}
    case R.Reach.never{} R.History.write{_, _}:
      {==}
    case R.Reach.never{} R.History.pass{_}:
      {==}
    case R.Reach.between{} R.History.start{_}:
      {==}
    case R.Reach.between{} R.History.write{_, _}:
      {==}
    case R.Reach.between{} R.History.pass{_}:
      {==}
    case R.Reach.always{} R.History.start{_}:
      {==}
    case R.Reach.always{} R.History.write{_, _}:
      {==}
    case R.Reach.always{} R.History.pass{_}:
      {==}

def current(+r: R.Reach, +h: R.History) ->
  {R.History.block(r, h) == R.Block{R.History.image(h), Cached(h, r)} : R.Block}:
  match h:
    case R.History.start{_}:
      {==}
    case R.History.write{+before, +bs}:
      Equal.cong(R.Block, R.Block, b => R.Block.write(b, bs), R.History.block(r, before),
        R.Block{R.History.image(before), Cached(before, r)}, current(r, before))
    case R.History.pass{+before}:
      +b: R.Block = R.Block{R.History.image(before), Cached(before, r)}
      +sent: R.Hand = R.Hand{R.History.copy(r, before), R.Block{R.History.image(before), Cached(R.History.pass{before}, r)}}
      Equal.cong(R.Hand, R.Block, g => R.Hand.block(g), R.Block.give(r, R.History.block(r, before)), sent,
        Equal.trans(R.Hand, R.Block.give(r, R.History.block(r, before)), R.Block.give(r, b), sent,
          Equal.cong(R.Block, R.Hand, x => R.Block.give(r, x), R.History.block(r, before), b, current(r, before)),
          given(r, before)))

def read(+r: R.Reach, +h: R.History) ->
  {R.Block.read(r, R.Block{R.History.image(h), Cached(R.History.pass{h}, r)}) == Some{R.History.image(h)} : Maybe<&2, R.Snapshot>}:
  match r:
    case R.Reach.never{}:
      {==}
    case R.Reach.between{}:
      {==}
    case R.Reach.always{}:
      {==}

def R.handover_keeps_the_current_value(r, h):
  +b: R.Block = R.Block{R.History.image(h), Cached(h, r)}
  +sent: R.Hand = R.Hand{R.History.copy(r, h), R.Block{R.History.image(h), Cached(R.History.pass{h}, r)}}
  +g = R.Block.give(r, R.History.block(r, h))
  +e = Equal.trans(R.Hand, g, R.Block.give(r, b), sent,
    Equal.cong(R.Block, R.Hand, x => R.Block.give(r, x), R.History.block(r, h), b, current(r, h)), given(r, h))
  (Equal.trans(Maybe<&2, R.Snapshot>, R.Block.read(r, R.Hand.block(g)), R.Block.read(r, R.Hand.block(sent)), Some{R.History.image(h)},
      Equal.cong(R.Hand, Maybe<&2, R.Snapshot>, x => R.Block.read(r, R.Hand.block(x)), g, sent, e), read(r, h)),
    Equal.cong(R.Hand, Maybe<&2, R.Snapshot>, x => R.Hand.copy(x), g, sent, e))
