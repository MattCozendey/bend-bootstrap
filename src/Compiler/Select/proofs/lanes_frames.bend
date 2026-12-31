# lanes: frames below frames
# =========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl

def Fs() -> Data:
  List<&2, Fl.Frame>

def On(js: Fs(), fs: Fs()) -> Fs():
  List.append(&2, Fl.Frame, js, fs)

def on.nil(js: Fs()) -> {On(js, Nil{}) == js : Fs()}:
  K.app.nil(Fl.Frame, js)

def on.on(js: Fs(), +fs: Fs(), +gs: Fs()) -> {On(On(js, fs), gs) == On(js, On(fs, gs)) : Fs()}:
  K.app.assoc(Fl.Frame, js, fs, gs)
