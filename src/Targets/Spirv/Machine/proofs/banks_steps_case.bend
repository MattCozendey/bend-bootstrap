import Base
import ../../Model/shared/memory.bend as Mm
import ./board_case.bend as Ca
import ./banks_text.bend as T
import ./banks_case.bend as Bc
import ./banks_steps_text.bend as X
import ./banks_steps.bend as St

# The first two turns of a dispatch of four lanes, from a state of ./banks_case.bend
# ==================================================================================

# all lanes read the bank 1 in it, and the bank 0 in the next one
def start() -> X.Now(Bc.M1(), 1n, False{}, 0n, 4n):
  St.begins()(Bc.M1())(1n)(False{})(4n)(Bc.fine.four())

# the first lane is back at 0, and counts for the classes from 4 on
def One() -> Mm.Buffers:
  Bc.Memory([Ca.Put{1n, 48n, 1}, Ca.Put{2n, 48n, 1}, Ca.Put{3n, 48n, 1}])

def Two() -> Mm.Buffers:
  Bc.Memory([Ca.Put{2n, 48n, 1}, Ca.Put{3n, 48n, 1}])

def one() -> X.Took(Bc.M1(), One(), 1n, 0n, 4n):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def two() -> X.Took(One(), Two(), 1n, 1n, 4n):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def after() -> X.Now(Two(), 1n, False{}, 2n, 4n):
  St.steps()(One())(Two())(1n)(2n)(False{})(1n)({==})({==})(St.steps()(Bc.M1())(One())(1n)(2n)(False{})(0n)({==})({==})(start())(one()))(two())

# the lanes 0, 1 and 4 read the bank 0 next, and 2 and 3 still the bank 1
def between() -> {X.Next(False{}, 2n, 4n, 0n) == False{} : Bool} & {X.Next(False{}, 2n, 4n, 1n) == False{} : Bool} & {X.Next(False{}, 2n, 4n, 2n) == True{} : Bool} & {X.Next(False{}, 2n, 4n, 3n) == True{} : Bool} & {X.Next(False{}, 2n, 4n, 4n) == False{} : Bool}:
  ({==}, ({==}, ({==}, ({==}, {==}))))
