# The helpers and the collector of a lane make no frame
# ======================================================
#
# FACT helpers, collectors: the functions that a block calls, and those that the collector calls, make no frame and call each other alone. FACT all: nor does the collector itself, for any number of words, before it goes on with the
# function that asked. Made by handover/inside/quiets.py

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ./lane_funs.bend as Lf
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu

def Collectors() -> List<&2, Nat>:
  [8n, 9n, 10n, 11n, 12n, 13n, 14n, 15n, 16n, 17n, 92n, 93n, 94n, 95n, 96n, 97n, 98n, 101n, 103n, 90n, 77n, 76n, 78n, 79n, 99n, 100n, 102n, 73n, 74n, 75n, 104n, 105n, 106n, 107n, 108n, 109n, 110n, 91n, 84n, 85n, 86n, 87n, 88n, 89n]

def helpers.u19(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{19n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u1(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{1n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u2(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{2n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u3(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{3n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u18(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{18n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u20(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{20n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u40(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{40n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u41(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{41n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u69(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{69n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u70(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{70n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u71(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{71n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u72(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{72n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u73(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{73n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u74(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{74n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u75(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{75n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u76(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{76n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u77(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{77n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u78(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{78n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u79(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{79n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u80(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{80n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u81(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{81n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u82(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{82n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u83(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{83n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u84(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{84n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u85(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{85n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u86(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{86n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u87(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{87n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u88(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{88n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u89(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{89n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u90(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{90n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u91(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{91n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u96(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{96n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u99(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{99n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u100(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{100n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u102(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{102n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u104(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{104n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u105(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{105n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u106(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{106n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u107(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{107n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u108(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{108n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u109(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{109n}), Lg.Helpers()) == True{} : Bool}:
  {==}

def helpers.u110(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{110n}), Lg.Helpers()) == True{} : Bool}:
  {==}

# FACT
def helpers(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ru.Stills(Lg.Helpers(), Lf.Funs(y, st, ps)):
  (helpers.u19(y, st, ps), (helpers.u1(y, st, ps), (helpers.u2(y, st, ps), (helpers.u3(y, st, ps), (helpers.u18(y, st, ps), (helpers.u20(y, st, ps), (helpers.u40(y, st, ps), (helpers.u41(y, st, ps), (helpers.u69(y, st, ps), (helpers.u70(y, st, ps), (helpers.u71(y, st, ps), (helpers.u72(y, st, ps), (helpers.u73(y, st, ps), (helpers.u74(y, st, ps), (helpers.u75(y, st, ps), (helpers.u76(y, st, ps), (helpers.u77(y, st, ps), (helpers.u78(y, st, ps), (helpers.u79(y, st, ps), (helpers.u80(y, st, ps), (helpers.u81(y, st, ps), (helpers.u82(y, st, ps), (helpers.u83(y, st, ps), (helpers.u84(y, st, ps), (helpers.u85(y, st, ps), (helpers.u86(y, st, ps), (helpers.u87(y, st, ps), (helpers.u88(y, st, ps), (helpers.u89(y, st, ps), (helpers.u90(y, st, ps), (helpers.u91(y, st, ps), (helpers.u96(y, st, ps), (helpers.u99(y, st, ps), (helpers.u100(y, st, ps), (helpers.u102(y, st, ps), (helpers.u104(y, st, ps), (helpers.u105(y, st, ps), (helpers.u106(y, st, ps), (helpers.u107(y, st, ps), (helpers.u108(y, st, ps), (helpers.u109(y, st, ps), (helpers.u110(y, st, ps), Unit{}))))))))))))))))))))))))))))))))))))))))))

def collectors.u8(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{8n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u9(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{9n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u10(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{10n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u11(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{11n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u12(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{12n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u13(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{13n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u14(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{14n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u15(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{15n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u16(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{16n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u17(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{17n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u92(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{92n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u93(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{93n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u94(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{94n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u95(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{95n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u96(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{96n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u97(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{97n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u98(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{98n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u101(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{101n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u103(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{103n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u90(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{90n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u77(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{77n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u76(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{76n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u78(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{78n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u79(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{79n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u99(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{99n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u100(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{100n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u102(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{102n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u73(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{73n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u74(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{74n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u75(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{75n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u104(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{104n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u105(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{105n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u106(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{106n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u107(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{107n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u108(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{108n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u109(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{109n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u110(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{110n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u91(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{91n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u84(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{84n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u85(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{85n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u86(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{86n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u87(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{87n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u88(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{88n}), Collectors()) == True{} : Bool}:
  {==}

def collectors.u89(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Ru.Code.still(Nt.Fun.find(Lf.Funs(y, st, ps), Nt.Fn.rt{89n}), Collectors()) == True{} : Bool}:
  {==}

# FACT
def collectors(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Ru.Stills(Collectors(), Lf.Funs(y, st, ps)):
  (collectors.u8(y, st, ps), (collectors.u9(y, st, ps), (collectors.u10(y, st, ps), (collectors.u11(y, st, ps), (collectors.u12(y, st, ps), (collectors.u13(y, st, ps), (collectors.u14(y, st, ps), (collectors.u15(y, st, ps), (collectors.u16(y, st, ps), (collectors.u17(y, st, ps), (collectors.u92(y, st, ps), (collectors.u93(y, st, ps), (collectors.u94(y, st, ps), (collectors.u95(y, st, ps), (collectors.u96(y, st, ps), (collectors.u97(y, st, ps), (collectors.u98(y, st, ps), (collectors.u101(y, st, ps), (collectors.u103(y, st, ps), (collectors.u90(y, st, ps), (collectors.u77(y, st, ps), (collectors.u76(y, st, ps), (collectors.u78(y, st, ps), (collectors.u79(y, st, ps), (collectors.u99(y, st, ps), (collectors.u100(y, st, ps), (collectors.u102(y, st, ps), (collectors.u73(y, st, ps), (collectors.u74(y, st, ps), (collectors.u75(y, st, ps), (collectors.u104(y, st, ps), (collectors.u105(y, st, ps), (collectors.u106(y, st, ps), (collectors.u107(y, st, ps), (collectors.u108(y, st, ps), (collectors.u109(y, st, ps), (collectors.u110(y, st, ps), (collectors.u91(y, st, ps), (collectors.u84(y, st, ps), (collectors.u85(y, st, ps), (collectors.u86(y, st, ps), (collectors.u87(y, st, ps), (collectors.u88(y, st, ps), (collectors.u89(y, st, ps), Unit{}))))))))))))))))))))))))))))))))))))))))))))

def save(n: Nat, +a: Nt.Exp, +i: Nat, +c: Nt.Ins, h: {Mu.mute(c, Collectors()) == True{} : Bool}) -> {Mu.mute(Rt.Ins.save(n, a, i, c), Collectors()) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      save(p, a, 1n+i, c, h)

# FACT
def all(+n: Nat) -> {Mu.mute(Lq.Code.all(n), Collectors()) == True{} : Bool}:
  save(n, Rt.L(4n+n), 0n, Lq.Code.watch(n), {==})
