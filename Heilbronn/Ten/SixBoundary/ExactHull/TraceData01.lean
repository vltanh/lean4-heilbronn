module

public import Heilbronn.Ten.SixBoundary.ExactHull.Signs
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.LineCut

/-! The printed orientation tree for one lower-line root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cover SignTrace
open TwoLowerCaps (TopDeduction topReplay)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def assumptionsN0000 : List SFact := [Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false]

def initialN0000 : List SFact := assumptionsN0000 ++ startingSigns false

def deductionsN0000 : List TopDeduction :=
  [.basic (.plucker ⟨3,0,2,1,8⟩ (Bracket.fact (3,0,8) false)),
   .basic (.plucker ⟨3,0,2,1,9⟩ (Bracket.fact (3,0,9) false)),
   .basic (.plucker ⟨3,0,5,1,6⟩ (Bracket.fact (3,5,6) true)),
   .basic (.plucker ⟨3,0,5,1,7⟩ (Bracket.fact (3,5,7) true)),
   .basic (.plucker ⟨1,0,2,3,8⟩ (Bracket.fact (1,2,8) true)),
   .basic (.plucker ⟨1,0,2,3,9⟩ (Bracket.fact (1,2,9) true)),
   .basic (.plucker ⟨1,0,3,4,6⟩ (Bracket.fact (1,4,6) false)),
   .basic (.plucker ⟨1,0,3,4,7⟩ (Bracket.fact (1,4,7) false)),
   .basic (.plucker ⟨6,3,1,7,8⟩ (Bracket.fact (6,7,8) false)),
   .basic (.plucker ⟨6,3,1,7,9⟩ (Bracket.fact (6,7,9) false))]

def signsN0000 : List SFact := (deductionsN0000.reverse.map TopDeduction.fact) ++ initialN0000

theorem traceN0000_checked : topReplay initialN0000 deductionsN0000 = some signsN0000 := by
  decide +kernel

def assumptionsN0001 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) false]

def initialN0001 : List SFact := assumptionsN0001 ++ signsN0000

def deductionsN0001 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) true)),
   .basic (.plucker ⟨9,3,4,1,8⟩ (Bracket.fact (9,4,1) true))]

def signsN0001 : List SFact := (deductionsN0001.reverse.map TopDeduction.fact) ++ initialN0001

theorem traceN0001_checked : topReplay initialN0001 deductionsN0001 = some signsN0001 := by
  decide +kernel

def assumptionsN0002 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0002 : List SFact := assumptionsN0002 ++ signsN0001

def deductionsN0002 : List TopDeduction := []

def signsN0002 : List SFact := (deductionsN0002.reverse.map TopDeduction.fact) ++ initialN0002

theorem traceN0002_checked : topReplay initialN0002 deductionsN0002 = some signsN0002 := by
  decide +kernel

def assumptionsN0003 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0003 : List SFact := assumptionsN0003 ++ signsN0002

def deductionsN0003 : List TopDeduction := []

def signsN0003 : List SFact := (deductionsN0003.reverse.map TopDeduction.fact) ++ initialN0003

theorem traceN0003_checked : topReplay initialN0003 deductionsN0003 = some signsN0003 := by
  decide +kernel

def assumptionsN0004 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0004 : List SFact := assumptionsN0004 ++ signsN0003

def deductionsN0004 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false))]

def signsN0004 : List SFact := (deductionsN0004.reverse.map TopDeduction.fact) ++ initialN0004

theorem traceN0004_checked : topReplay initialN0004 deductionsN0004 = some signsN0004 := by
  decide +kernel

def assumptionsN0005 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0005 : List SFact := assumptionsN0005 ++ signsN0004

def deductionsN0005 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0005 : List SFact := (deductionsN0005.reverse.map TopDeduction.fact) ++ initialN0005

theorem traceN0005_checked : topReplay initialN0005 deductionsN0005 = some signsN0005 := by
  decide +kernel

def assumptionsN0006 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0006 : List SFact := assumptionsN0006 ++ signsN0004

def deductionsN0006 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0006 : List SFact := (deductionsN0006.reverse.map TopDeduction.fact) ++ initialN0006

theorem traceN0006_checked : topReplay initialN0006 deductionsN0006 = some signsN0006 := by
  decide +kernel

def assumptionsN0007 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0007 : List SFact := assumptionsN0007 ++ signsN0006

def deductionsN0007 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0007 : List SFact := (deductionsN0007.reverse.map TopDeduction.fact) ++ initialN0007

theorem traceN0007_checked : topReplay initialN0007 deductionsN0007 = some signsN0007 := by
  decide +kernel

def assumptionsN0008 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0008 : List SFact := assumptionsN0008 ++ signsN0006

def deductionsN0008 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0008 : List SFact := (deductionsN0008.reverse.map TopDeduction.fact) ++ initialN0008

theorem traceN0008_checked : topReplay initialN0008 deductionsN0008 = some signsN0008 := by
  decide +kernel

def assumptionsN0009 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0009 : List SFact := assumptionsN0009 ++ signsN0006

def deductionsN0009 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0009 : List SFact := (deductionsN0009.reverse.map TopDeduction.fact) ++ initialN0009

theorem traceN0009_checked : topReplay initialN0009 deductionsN0009 = some signsN0009 := by
  decide +kernel

def assumptionsN0010 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0010 : List SFact := assumptionsN0010 ++ signsN0009

def deductionsN0010 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false))]

def signsN0010 : List SFact := (deductionsN0010.reverse.map TopDeduction.fact) ++ initialN0010

theorem traceN0010_checked : topReplay initialN0010 deductionsN0010 = some signsN0010 := by
  decide +kernel

def assumptionsN0011 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0011 : List SFact := assumptionsN0011 ++ signsN0009

def deductionsN0011 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false))]

def signsN0011 : List SFact := (deductionsN0011.reverse.map TopDeduction.fact) ++ initialN0011

theorem traceN0011_checked : topReplay initialN0011 deductionsN0011 = some signsN0011 := by
  decide +kernel

def assumptionsN0012 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0012 : List SFact := assumptionsN0012 ++ signsN0009

def deductionsN0012 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false))]

def signsN0012 : List SFact := (deductionsN0012.reverse.map TopDeduction.fact) ++ initialN0012

theorem traceN0012_checked : topReplay initialN0012 deductionsN0012 = some signsN0012 := by
  decide +kernel

def assumptionsN0013 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0013 : List SFact := assumptionsN0013 ++ signsN0009

def deductionsN0013 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0013 : List SFact := (deductionsN0013.reverse.map TopDeduction.fact) ++ initialN0013

theorem traceN0013_checked : topReplay initialN0013 deductionsN0013 = some signsN0013 := by
  decide +kernel

def assumptionsN0014 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0014 : List SFact := assumptionsN0014 ++ signsN0009

def deductionsN0014 : List TopDeduction := []

def signsN0014 : List SFact := (deductionsN0014.reverse.map TopDeduction.fact) ++ initialN0014

theorem traceN0014_checked : topReplay initialN0014 deductionsN0014 = some signsN0014 := by
  decide +kernel

def assumptionsN0015 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0015 : List SFact := assumptionsN0015 ++ signsN0009

def deductionsN0015 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0015 : List SFact := (deductionsN0015.reverse.map TopDeduction.fact) ++ initialN0015

theorem traceN0015_checked : topReplay initialN0015 deductionsN0015 = some signsN0015 := by
  decide +kernel

def assumptionsN0016 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0016 : List SFact := assumptionsN0016 ++ signsN0004

def deductionsN0016 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0016 : List SFact := (deductionsN0016.reverse.map TopDeduction.fact) ++ initialN0016

theorem traceN0016_checked : topReplay initialN0016 deductionsN0016 = some signsN0016 := by
  decide +kernel

def assumptionsN0017 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0017 : List SFact := assumptionsN0017 ++ signsN0016

def deductionsN0017 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,4,7,8⟩ (Bracket.fact (2,4,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0017 : List SFact := (deductionsN0017.reverse.map TopDeduction.fact) ++ initialN0017

theorem traceN0017_checked : topReplay initialN0017 deductionsN0017 = some signsN0017 := by
  decide +kernel

def assumptionsN0018 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0018 : List SFact := assumptionsN0018 ++ signsN0016

def deductionsN0018 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0018 : List SFact := (deductionsN0018.reverse.map TopDeduction.fact) ++ initialN0018

theorem traceN0018_checked : topReplay initialN0018 deductionsN0018 = some signsN0018 := by
  decide +kernel

def assumptionsN0019 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0019 : List SFact := assumptionsN0019 ++ signsN0016

def deductionsN0019 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0019 : List SFact := (deductionsN0019.reverse.map TopDeduction.fact) ++ initialN0019

theorem traceN0019_checked : topReplay initialN0019 deductionsN0019 = some signsN0019 := by
  decide +kernel

def assumptionsN0020 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0020 : List SFact := assumptionsN0020 ++ signsN0019

def deductionsN0020 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0020 : List SFact := (deductionsN0020.reverse.map TopDeduction.fact) ++ initialN0020

theorem traceN0020_checked : topReplay initialN0020 deductionsN0020 = some signsN0020 := by
  decide +kernel

def assumptionsN0021 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0021 : List SFact := assumptionsN0021 ++ signsN0019

def deductionsN0021 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0021 : List SFact := (deductionsN0021.reverse.map TopDeduction.fact) ++ initialN0021

theorem traceN0021_checked : topReplay initialN0021 deductionsN0021 = some signsN0021 := by
  decide +kernel

def assumptionsN0022 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0022 : List SFact := assumptionsN0022 ++ signsN0019

def deductionsN0022 : List TopDeduction := []

def signsN0022 : List SFact := (deductionsN0022.reverse.map TopDeduction.fact) ++ initialN0022

theorem traceN0022_checked : topReplay initialN0022 deductionsN0022 = some signsN0022 := by
  decide +kernel

def assumptionsN0023 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0023 : List SFact := assumptionsN0023 ++ signsN0019

def deductionsN0023 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false))]

def signsN0023 : List SFact := (deductionsN0023.reverse.map TopDeduction.fact) ++ initialN0023

theorem traceN0023_checked : topReplay initialN0023 deductionsN0023 = some signsN0023 := by
  decide +kernel

def assumptionsN0024 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0024 : List SFact := assumptionsN0024 ++ signsN0019

def deductionsN0024 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0024 : List SFact := (deductionsN0024.reverse.map TopDeduction.fact) ++ initialN0024

theorem traceN0024_checked : topReplay initialN0024 deductionsN0024 = some signsN0024 := by
  decide +kernel

def assumptionsN0025 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0025 : List SFact := assumptionsN0025 ++ signsN0019

def deductionsN0025 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0025 : List SFact := (deductionsN0025.reverse.map TopDeduction.fact) ++ initialN0025

theorem traceN0025_checked : topReplay initialN0025 deductionsN0025 = some signsN0025 := by
  decide +kernel

def assumptionsN0026 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0026 : List SFact := assumptionsN0026 ++ signsN0019

def deductionsN0026 : List TopDeduction := []

def signsN0026 : List SFact := (deductionsN0026.reverse.map TopDeduction.fact) ++ initialN0026

theorem traceN0026_checked : topReplay initialN0026 deductionsN0026 = some signsN0026 := by
  decide +kernel

def assumptionsN0027 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0027 : List SFact := assumptionsN0027 ++ signsN0019

def deductionsN0027 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true))]

def signsN0027 : List SFact := (deductionsN0027.reverse.map TopDeduction.fact) ++ initialN0027

theorem traceN0027_checked : topReplay initialN0027 deductionsN0027 = some signsN0027 := by
  decide +kernel

def assumptionsN0028 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0028 : List SFact := assumptionsN0028 ++ signsN0019

def deductionsN0028 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0028 : List SFact := (deductionsN0028.reverse.map TopDeduction.fact) ++ initialN0028

theorem traceN0028_checked : topReplay initialN0028 deductionsN0028 = some signsN0028 := by
  decide +kernel

def assumptionsN0029 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0029 : List SFact := assumptionsN0029 ++ signsN0003

def deductionsN0029 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0029 : List SFact := (deductionsN0029.reverse.map TopDeduction.fact) ++ initialN0029

theorem traceN0029_checked : topReplay initialN0029 deductionsN0029 = some signsN0029 := by
  decide +kernel

def assumptionsN0030 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0030 : List SFact := assumptionsN0030 ++ signsN0029

def deductionsN0030 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0030 : List SFact := (deductionsN0030.reverse.map TopDeduction.fact) ++ initialN0030

theorem traceN0030_checked : topReplay initialN0030 deductionsN0030 = some signsN0030 := by
  decide +kernel

def assumptionsN0031 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0031 : List SFact := assumptionsN0031 ++ signsN0029

def deductionsN0031 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0031 : List SFact := (deductionsN0031.reverse.map TopDeduction.fact) ++ initialN0031

theorem traceN0031_checked : topReplay initialN0031 deductionsN0031 = some signsN0031 := by
  decide +kernel

def assumptionsN0032 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0032 : List SFact := assumptionsN0032 ++ signsN0031

def deductionsN0032 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩)]

def signsN0032 : List SFact := (deductionsN0032.reverse.map TopDeduction.fact) ++ initialN0032

theorem traceN0032_checked : topReplay initialN0032 deductionsN0032 = some signsN0032 := by
  decide +kernel

def assumptionsN0033 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0033 : List SFact := assumptionsN0033 ++ signsN0031

def deductionsN0033 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0033 : List SFact := (deductionsN0033.reverse.map TopDeduction.fact) ++ initialN0033

theorem traceN0033_checked : topReplay initialN0033 deductionsN0033 = some signsN0033 := by
  decide +kernel

def assumptionsN0034 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0034 : List SFact := assumptionsN0034 ++ signsN0031

def deductionsN0034 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩)]

def signsN0034 : List SFact := (deductionsN0034.reverse.map TopDeduction.fact) ++ initialN0034

theorem traceN0034_checked : topReplay initialN0034 deductionsN0034 = some signsN0034 := by
  decide +kernel

def assumptionsN0035 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0035 : List SFact := assumptionsN0035 ++ signsN0031

def deductionsN0035 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨2,8,1,9,2,4⟩)]

def signsN0035 : List SFact := (deductionsN0035.reverse.map TopDeduction.fact) ++ initialN0035

theorem traceN0035_checked : topReplay initialN0035 deductionsN0035 = some signsN0035 := by
  decide +kernel

def assumptionsN0036 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0036 : List SFact := assumptionsN0036 ++ signsN0031

def deductionsN0036 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0036 : List SFact := (deductionsN0036.reverse.map TopDeduction.fact) ++ initialN0036

theorem traceN0036_checked : topReplay initialN0036 deductionsN0036 = some signsN0036 := by
  decide +kernel

def assumptionsN0037 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0037 : List SFact := assumptionsN0037 ++ signsN0031

def deductionsN0037 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩)]

def signsN0037 : List SFact := (deductionsN0037.reverse.map TopDeduction.fact) ++ initialN0037

theorem traceN0037_checked : topReplay initialN0037 deductionsN0037 = some signsN0037 := by
  decide +kernel

def assumptionsN0038 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0038 : List SFact := assumptionsN0038 ++ signsN0003

def deductionsN0038 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0038 : List SFact := (deductionsN0038.reverse.map TopDeduction.fact) ++ initialN0038

theorem traceN0038_checked : topReplay initialN0038 deductionsN0038 = some signsN0038 := by
  decide +kernel

def assumptionsN0039 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0039 : List SFact := assumptionsN0039 ++ signsN0003

def deductionsN0039 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0039 : List SFact := (deductionsN0039.reverse.map TopDeduction.fact) ++ initialN0039

theorem traceN0039_checked : topReplay initialN0039 deductionsN0039 = some signsN0039 := by
  decide +kernel

def assumptionsN0040 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0040 : List SFact := assumptionsN0040 ++ signsN0003

def deductionsN0040 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩)]

def signsN0040 : List SFact := (deductionsN0040.reverse.map TopDeduction.fact) ++ initialN0040

theorem traceN0040_checked : topReplay initialN0040 deductionsN0040 = some signsN0040 := by
  decide +kernel

def assumptionsN0041 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0041 : List SFact := assumptionsN0041 ++ signsN0003

def deductionsN0041 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0041 : List SFact := (deductionsN0041.reverse.map TopDeduction.fact) ++ initialN0041

theorem traceN0041_checked : topReplay initialN0041 deductionsN0041 = some signsN0041 := by
  decide +kernel

def assumptionsN0042 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0042 : List SFact := assumptionsN0042 ++ signsN0003

def deductionsN0042 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0042 : List SFact := (deductionsN0042.reverse.map TopDeduction.fact) ++ initialN0042

theorem traceN0042_checked : topReplay initialN0042 deductionsN0042 = some signsN0042 := by
  decide +kernel

def assumptionsN0043 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0043 : List SFact := assumptionsN0043 ++ signsN0003

def deductionsN0043 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩)]

def signsN0043 : List SFact := (deductionsN0043.reverse.map TopDeduction.fact) ++ initialN0043

theorem traceN0043_checked : topReplay initialN0043 deductionsN0043 = some signsN0043 := by
  decide +kernel

def assumptionsN0044 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0044 : List SFact := assumptionsN0044 ++ signsN0003

def deductionsN0044 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0044 : List SFact := (deductionsN0044.reverse.map TopDeduction.fact) ++ initialN0044

theorem traceN0044_checked : topReplay initialN0044 deductionsN0044 = some signsN0044 := by
  decide +kernel

def assumptionsN0045 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0045 : List SFact := assumptionsN0045 ++ signsN0002

def deductionsN0045 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,4,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) true)),
   .basic (.plucker ⟨9,4,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0045 : List SFact := (deductionsN0045.reverse.map TopDeduction.fact) ++ initialN0045

theorem traceN0045_checked : topReplay initialN0045 deductionsN0045 = some signsN0045 := by
  decide +kernel

def assumptionsN0046 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0046 : List SFact := assumptionsN0046 ++ signsN0045

def deductionsN0046 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,6,8) true)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,6,8) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩),
   .basic (.via ⟨2,3,4,6,5,2⟩)]

def signsN0046 : List SFact := (deductionsN0046.reverse.map TopDeduction.fact) ++ initialN0046

theorem traceN0046_checked : topReplay initialN0046 deductionsN0046 = some signsN0046 := by
  decide +kernel

def assumptionsN0047 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0047 : List SFact := assumptionsN0047 ++ signsN0045

def deductionsN0047 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,6,8) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩)]

def signsN0047 : List SFact := (deductionsN0047.reverse.map TopDeduction.fact) ++ initialN0047

theorem traceN0047_checked : topReplay initialN0047 deductionsN0047 = some signsN0047 := by
  decide +kernel

def assumptionsN0048 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0048 : List SFact := assumptionsN0048 ++ signsN0045

def deductionsN0048 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0048 : List SFact := (deductionsN0048.reverse.map TopDeduction.fact) ++ initialN0048

theorem traceN0048_checked : topReplay initialN0048 deductionsN0048 = some signsN0048 := by
  decide +kernel

def assumptionsN0049 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0049 : List SFact := assumptionsN0049 ++ signsN0048

def deductionsN0049 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false))]

def signsN0049 : List SFact := (deductionsN0049.reverse.map TopDeduction.fact) ++ initialN0049

theorem traceN0049_checked : topReplay initialN0049 deductionsN0049 = some signsN0049 := by
  decide +kernel

def assumptionsN0050 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0050 : List SFact := assumptionsN0050 ++ signsN0049

def deductionsN0050 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,6,9⟩ (Bracket.fact (4,0,9) true)),
   .basic (.plucker ⟨4,2,3,6,9⟩ (Bracket.fact (4,2,9) true)),
   .basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true))]

def signsN0050 : List SFact := (deductionsN0050.reverse.map TopDeduction.fact) ++ initialN0050

theorem traceN0050_checked : topReplay initialN0050 deductionsN0050 = some signsN0050 := by
  decide +kernel

def assumptionsN0051 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0051 : List SFact := assumptionsN0051 ++ signsN0049

def deductionsN0051 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true))]

def signsN0051 : List SFact := (deductionsN0051.reverse.map TopDeduction.fact) ++ initialN0051

theorem traceN0051_checked : topReplay initialN0051 deductionsN0051 = some signsN0051 := by
  decide +kernel

def assumptionsN0052 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0052 : List SFact := assumptionsN0052 ++ signsN0049

def deductionsN0052 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0052 : List SFact := (deductionsN0052.reverse.map TopDeduction.fact) ++ initialN0052

theorem traceN0052_checked : topReplay initialN0052 deductionsN0052 = some signsN0052 := by
  decide +kernel

def assumptionsN0053 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0053 : List SFact := assumptionsN0053 ++ signsN0048

def deductionsN0053 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0053 : List SFact := (deductionsN0053.reverse.map TopDeduction.fact) ++ initialN0053

theorem traceN0053_checked : topReplay initialN0053 deductionsN0053 = some signsN0053 := by
  decide +kernel

def assumptionsN0054 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0054 : List SFact := assumptionsN0054 ++ signsN0048

def deductionsN0054 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0054 : List SFact := (deductionsN0054.reverse.map TopDeduction.fact) ++ initialN0054

theorem traceN0054_checked : topReplay initialN0054 deductionsN0054 = some signsN0054 := by
  decide +kernel

def assumptionsN0055 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0055 : List SFact := assumptionsN0055 ++ signsN0048

def deductionsN0055 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0055 : List SFact := (deductionsN0055.reverse.map TopDeduction.fact) ++ initialN0055

theorem traceN0055_checked : topReplay initialN0055 deductionsN0055 = some signsN0055 := by
  decide +kernel

def assumptionsN0056 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0056 : List SFact := assumptionsN0056 ++ signsN0048

def deductionsN0056 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩)]

def signsN0056 : List SFact := (deductionsN0056.reverse.map TopDeduction.fact) ++ initialN0056

theorem traceN0056_checked : topReplay initialN0056 deductionsN0056 = some signsN0056 := by
  decide +kernel

def assumptionsN0057 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0057 : List SFact := assumptionsN0057 ++ signsN0048

def deductionsN0057 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨2,8,1,9,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0057 : List SFact := (deductionsN0057.reverse.map TopDeduction.fact) ++ initialN0057

theorem traceN0057_checked : topReplay initialN0057 deductionsN0057 = some signsN0057 := by
  decide +kernel

def assumptionsN0058 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0058 : List SFact := assumptionsN0058 ++ signsN0048

def deductionsN0058 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false))]

def signsN0058 : List SFact := (deductionsN0058.reverse.map TopDeduction.fact) ++ initialN0058

theorem traceN0058_checked : topReplay initialN0058 deductionsN0058 = some signsN0058 := by
  decide +kernel

def assumptionsN0059 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0059 : List SFact := assumptionsN0059 ++ signsN0048

def deductionsN0059 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩)]

def signsN0059 : List SFact := (deductionsN0059.reverse.map TopDeduction.fact) ++ initialN0059

theorem traceN0059_checked : topReplay initialN0059 deductionsN0059 = some signsN0059 := by
  decide +kernel

def assumptionsN0060 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0060 : List SFact := assumptionsN0060 ++ signsN0048

def deductionsN0060 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,8,1,9,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,1,9,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0060 : List SFact := (deductionsN0060.reverse.map TopDeduction.fact) ++ initialN0060

theorem traceN0060_checked : topReplay initialN0060 deductionsN0060 = some signsN0060 := by
  decide +kernel

def assumptionsN0061 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0061 : List SFact := assumptionsN0061 ++ signsN0001

def deductionsN0061 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) true)),
   .basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨8,4,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,4,1,6,7⟩ (Bracket.fact (8,4,7) true)),
   .basic (.plucker ⟨8,5,1,6,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) true)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) true)),
   .basic (.plucker ⟨9,4,5,1,6⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,4,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0061 : List SFact := (deductionsN0061.reverse.map TopDeduction.fact) ++ initialN0061

theorem traceN0061_checked : topReplay initialN0061 deductionsN0061 = some signsN0061 := by
  decide +kernel

def assumptionsN0062 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0062 : List SFact := assumptionsN0062 ++ signsN0000

def deductionsN0062 : List TopDeduction := []

def signsN0062 : List SFact := (deductionsN0062.reverse.map TopDeduction.fact) ++ initialN0062

theorem traceN0062_checked : topReplay initialN0062 deductionsN0062 = some signsN0062 := by
  decide +kernel

def assumptionsN0063 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0063 : List SFact := assumptionsN0063 ++ signsN0062

def deductionsN0063 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) false))]

def signsN0063 : List SFact := (deductionsN0063.reverse.map TopDeduction.fact) ++ initialN0063

theorem traceN0063_checked : topReplay initialN0063 deductionsN0063 = some signsN0063 := by
  decide +kernel

def assumptionsN0064 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0064 : List SFact := assumptionsN0064 ++ signsN0063

def deductionsN0064 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false))]

def signsN0064 : List SFact := (deductionsN0064.reverse.map TopDeduction.fact) ++ initialN0064

theorem traceN0064_checked : topReplay initialN0064 deductionsN0064 = some signsN0064 := by
  decide +kernel

def assumptionsN0065 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0065 : List SFact := assumptionsN0065 ++ signsN0064

def deductionsN0065 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0065 : List SFact := (deductionsN0065.reverse.map TopDeduction.fact) ++ initialN0065

theorem traceN0065_checked : topReplay initialN0065 deductionsN0065 = some signsN0065 := by
  decide +kernel

def assumptionsN0066 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0066 : List SFact := assumptionsN0066 ++ signsN0065

def deductionsN0066 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0066 : List SFact := (deductionsN0066.reverse.map TopDeduction.fact) ++ initialN0066

theorem traceN0066_checked : topReplay initialN0066 deductionsN0066 = some signsN0066 := by
  decide +kernel

def assumptionsN0067 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0067 : List SFact := assumptionsN0067 ++ signsN0065

def deductionsN0067 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0067 : List SFact := (deductionsN0067.reverse.map TopDeduction.fact) ++ initialN0067

theorem traceN0067_checked : topReplay initialN0067 deductionsN0067 = some signsN0067 := by
  decide +kernel

def assumptionsN0068 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0068 : List SFact := assumptionsN0068 ++ signsN0067

def deductionsN0068 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0068 : List SFact := (deductionsN0068.reverse.map TopDeduction.fact) ++ initialN0068

theorem traceN0068_checked : topReplay initialN0068 deductionsN0068 = some signsN0068 := by
  decide +kernel

def assumptionsN0069 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0069 : List SFact := assumptionsN0069 ++ signsN0067

def deductionsN0069 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0069 : List SFact := (deductionsN0069.reverse.map TopDeduction.fact) ++ initialN0069

theorem traceN0069_checked : topReplay initialN0069 deductionsN0069 = some signsN0069 := by
  decide +kernel

def assumptionsN0070 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0070 : List SFact := assumptionsN0070 ++ signsN0067

def deductionsN0070 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0070 : List SFact := (deductionsN0070.reverse.map TopDeduction.fact) ++ initialN0070

theorem traceN0070_checked : topReplay initialN0070 deductionsN0070 = some signsN0070 := by
  decide +kernel

def assumptionsN0071 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0071 : List SFact := assumptionsN0071 ++ signsN0070

def deductionsN0071 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) false))]

def signsN0071 : List SFact := (deductionsN0071.reverse.map TopDeduction.fact) ++ initialN0071

theorem traceN0071_checked : topReplay initialN0071 deductionsN0071 = some signsN0071 := by
  decide +kernel

def assumptionsN0072 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0072 : List SFact := assumptionsN0072 ++ signsN0070

def deductionsN0072 : List TopDeduction := []

def signsN0072 : List SFact := (deductionsN0072.reverse.map TopDeduction.fact) ++ initialN0072

theorem traceN0072_checked : topReplay initialN0072 deductionsN0072 = some signsN0072 := by
  decide +kernel

def assumptionsN0073 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0073 : List SFact := assumptionsN0073 ++ signsN0070

def deductionsN0073 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) false))]

def signsN0073 : List SFact := (deductionsN0073.reverse.map TopDeduction.fact) ++ initialN0073

theorem traceN0073_checked : topReplay initialN0073 deductionsN0073 = some signsN0073 := by
  decide +kernel

def assumptionsN0074 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0074 : List SFact := assumptionsN0074 ++ signsN0070

def deductionsN0074 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0074 : List SFact := (deductionsN0074.reverse.map TopDeduction.fact) ++ initialN0074

theorem traceN0074_checked : topReplay initialN0074 deductionsN0074 = some signsN0074 := by
  decide +kernel

def assumptionsN0075 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0075 : List SFact := assumptionsN0075 ++ signsN0070

def deductionsN0075 : List TopDeduction := []

def signsN0075 : List SFact := (deductionsN0075.reverse.map TopDeduction.fact) ++ initialN0075

theorem traceN0075_checked : topReplay initialN0075 deductionsN0075 = some signsN0075 := by
  decide +kernel

def assumptionsN0076 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0076 : List SFact := assumptionsN0076 ++ signsN0070

def deductionsN0076 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,9⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,5,9⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨9,0,3,5,7⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,5,7⟩ (Bracket.fact (9,2,5) true))]

def signsN0076 : List SFact := (deductionsN0076.reverse.map TopDeduction.fact) ++ initialN0076

theorem traceN0076_checked : topReplay initialN0076 deductionsN0076 = some signsN0076 := by
  decide +kernel

def assumptionsN0077 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0077 : List SFact := assumptionsN0077 ++ signsN0064

def deductionsN0077 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0077 : List SFact := (deductionsN0077.reverse.map TopDeduction.fact) ++ initialN0077

theorem traceN0077_checked : topReplay initialN0077 deductionsN0077 = some signsN0077 := by
  decide +kernel

def assumptionsN0078 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0078 : List SFact := assumptionsN0078 ++ signsN0077

def deductionsN0078 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,7,6,5,0⟩),
   .basic (.via ⟨2,3,7,6,5,2⟩)]

def signsN0078 : List SFact := (deductionsN0078.reverse.map TopDeduction.fact) ++ initialN0078

theorem traceN0078_checked : topReplay initialN0078 deductionsN0078 = some signsN0078 := by
  decide +kernel

def assumptionsN0079 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0079 : List SFact := assumptionsN0079 ++ signsN0077

def deductionsN0079 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) false))]

def signsN0079 : List SFact := (deductionsN0079.reverse.map TopDeduction.fact) ++ initialN0079

theorem traceN0079_checked : topReplay initialN0079 deductionsN0079 = some signsN0079 := by
  decide +kernel

def assumptionsN0080 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0080 : List SFact := assumptionsN0080 ++ signsN0077

def deductionsN0080 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,3,7,6,5,0⟩)]

def signsN0080 : List SFact := (deductionsN0080.reverse.map TopDeduction.fact) ++ initialN0080

theorem traceN0080_checked : topReplay initialN0080 deductionsN0080 = some signsN0080 := by
  decide +kernel

def assumptionsN0081 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0081 : List SFact := assumptionsN0081 ++ signsN0077

def deductionsN0081 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0081 : List SFact := (deductionsN0081.reverse.map TopDeduction.fact) ++ initialN0081

theorem traceN0081_checked : topReplay initialN0081 deductionsN0081 = some signsN0081 := by
  decide +kernel

def assumptionsN0082 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0082 : List SFact := assumptionsN0082 ++ signsN0077

def deductionsN0082 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0082 : List SFact := (deductionsN0082.reverse.map TopDeduction.fact) ++ initialN0082

theorem traceN0082_checked : topReplay initialN0082 deductionsN0082 = some signsN0082 := by
  decide +kernel

def assumptionsN0083 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0083 : List SFact := assumptionsN0083 ++ signsN0077

def deductionsN0083 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0083 : List SFact := (deductionsN0083.reverse.map TopDeduction.fact) ++ initialN0083

theorem traceN0083_checked : topReplay initialN0083 deductionsN0083 = some signsN0083 := by
  decide +kernel

def assumptionsN0084 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0084 : List SFact := assumptionsN0084 ++ signsN0064

def deductionsN0084 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0084 : List SFact := (deductionsN0084.reverse.map TopDeduction.fact) ++ initialN0084

theorem traceN0084_checked : topReplay initialN0084 deductionsN0084 = some signsN0084 := by
  decide +kernel

def assumptionsN0085 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0085 : List SFact := assumptionsN0085 ++ signsN0064

def deductionsN0085 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0085 : List SFact := (deductionsN0085.reverse.map TopDeduction.fact) ++ initialN0085

theorem traceN0085_checked : topReplay initialN0085 deductionsN0085 = some signsN0085 := by
  decide +kernel

def assumptionsN0086 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0086 : List SFact := assumptionsN0086 ++ signsN0064

def deductionsN0086 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true))]

def signsN0086 : List SFact := (deductionsN0086.reverse.map TopDeduction.fact) ++ initialN0086

theorem traceN0086_checked : topReplay initialN0086 deductionsN0086 = some signsN0086 := by
  decide +kernel

def assumptionsN0087 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0087 : List SFact := assumptionsN0087 ++ signsN0064

def deductionsN0087 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0087 : List SFact := (deductionsN0087.reverse.map TopDeduction.fact) ++ initialN0087

theorem traceN0087_checked : topReplay initialN0087 deductionsN0087 = some signsN0087 := by
  decide +kernel

def assumptionsN0088 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0088 : List SFact := assumptionsN0088 ++ signsN0063

def deductionsN0088 : List TopDeduction :=
  [.basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0088 : List SFact := (deductionsN0088.reverse.map TopDeduction.fact) ++ initialN0088

theorem traceN0088_checked : topReplay initialN0088 deductionsN0088 = some signsN0088 := by
  decide +kernel

def assumptionsN0089 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0089 : List SFact := assumptionsN0089 ++ signsN0088

def deductionsN0089 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false))]

def signsN0089 : List SFact := (deductionsN0089.reverse.map TopDeduction.fact) ++ initialN0089

theorem traceN0089_checked : topReplay initialN0089 deductionsN0089 = some signsN0089 := by
  decide +kernel

def assumptionsN0090 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0090 : List SFact := assumptionsN0090 ++ signsN0089

def deductionsN0090 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,4,6,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,4,6,9⟩ (Bracket.fact (5,2,9) true))]

def signsN0090 : List SFact := (deductionsN0090.reverse.map TopDeduction.fact) ++ initialN0090

theorem traceN0090_checked : topReplay initialN0090 deductionsN0090 = some signsN0090 := by
  decide +kernel

def assumptionsN0091 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0091 : List SFact := assumptionsN0091 ++ signsN0089

def deductionsN0091 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0091 : List SFact := (deductionsN0091.reverse.map TopDeduction.fact) ++ initialN0091

theorem traceN0091_checked : topReplay initialN0091 deductionsN0091 = some signsN0091 := by
  decide +kernel

def assumptionsN0092 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0092 : List SFact := assumptionsN0092 ++ signsN0091

def deductionsN0092 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,7,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩),
   .basic (.via ⟨2,3,8,9,4,2⟩)]

def signsN0092 : List SFact := (deductionsN0092.reverse.map TopDeduction.fact) ++ initialN0092

theorem traceN0092_checked : topReplay initialN0092 deductionsN0092 = some signsN0092 := by
  decide +kernel

def assumptionsN0093 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0093 : List SFact := assumptionsN0093 ++ signsN0091

def deductionsN0093 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨5,2,3,7,9⟩ (Bracket.fact (5,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true))]

def signsN0093 : List SFact := (deductionsN0093.reverse.map TopDeduction.fact) ++ initialN0093

theorem traceN0093_checked : topReplay initialN0093 deductionsN0093 = some signsN0093 := by
  decide +kernel

def assumptionsN0094 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0094 : List SFact := assumptionsN0094 ++ signsN0091

def deductionsN0094 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩)]

def signsN0094 : List SFact := (deductionsN0094.reverse.map TopDeduction.fact) ++ initialN0094

theorem traceN0094_checked : topReplay initialN0094 deductionsN0094 = some signsN0094 := by
  decide +kernel

def assumptionsN0095 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0095 : List SFact := assumptionsN0095 ++ signsN0091

def deductionsN0095 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0095 : List SFact := (deductionsN0095.reverse.map TopDeduction.fact) ++ initialN0095

theorem traceN0095_checked : topReplay initialN0095 deductionsN0095 = some signsN0095 := by
  decide +kernel

def assumptionsN0096 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0096 : List SFact := assumptionsN0096 ++ signsN0091

def deductionsN0096 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0096 : List SFact := (deductionsN0096.reverse.map TopDeduction.fact) ++ initialN0096

theorem traceN0096_checked : topReplay initialN0096 deductionsN0096 = some signsN0096 := by
  decide +kernel

def assumptionsN0097 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0097 : List SFact := assumptionsN0097 ++ signsN0091

def deductionsN0097 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0097 : List SFact := (deductionsN0097.reverse.map TopDeduction.fact) ++ initialN0097

theorem traceN0097_checked : topReplay initialN0097 deductionsN0097 = some signsN0097 := by
  decide +kernel

def assumptionsN0098 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0098 : List SFact := assumptionsN0098 ++ signsN0097

def deductionsN0098 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0098 : List SFact := (deductionsN0098.reverse.map TopDeduction.fact) ++ initialN0098

theorem traceN0098_checked : topReplay initialN0098 deductionsN0098 = some signsN0098 := by
  decide +kernel

def assumptionsN0099 : List SFact := [Bracket.fact (0,4,6) true]

def initialN0099 : List SFact := assumptionsN0099 ++ signsN0098

def deductionsN0099 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,9) true)),
   .basic (.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)),
   .basic (.plucker ⟨4,0,2,3,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0099 : List SFact := (deductionsN0099.reverse.map TopDeduction.fact) ++ initialN0099

theorem traceN0099_checked : topReplay initialN0099 deductionsN0099 = some signsN0099 := by
  decide +kernel

def assumptionsN0100 : List SFact := [Bracket.fact (0,4,6) false]

def initialN0100 : List SFact := assumptionsN0100 ++ signsN0098

def deductionsN0100 : List TopDeduction := []

def signsN0100 : List SFact := (deductionsN0100.reverse.map TopDeduction.fact) ++ initialN0100

theorem traceN0100_checked : topReplay initialN0100 deductionsN0100 = some signsN0100 := by
  decide +kernel

def assumptionsN0101 : List SFact := [Bracket.fact (2,4,6) true]

def initialN0101 : List SFact := assumptionsN0101 ++ signsN0100

def deductionsN0101 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,9) true))]

def signsN0101 : List SFact := (deductionsN0101.reverse.map TopDeduction.fact) ++ initialN0101

theorem traceN0101_checked : topReplay initialN0101 deductionsN0101 = some signsN0101 := by
  decide +kernel

def assumptionsN0102 : List SFact := [Bracket.fact (2,4,6) false]

def initialN0102 : List SFact := assumptionsN0102 ++ signsN0100

def deductionsN0102 : List TopDeduction := []

def signsN0102 : List SFact := (deductionsN0102.reverse.map TopDeduction.fact) ++ initialN0102

theorem traceN0102_checked : topReplay initialN0102 deductionsN0102 = some signsN0102 := by
  decide +kernel

def assumptionsN0103 : List SFact := [Bracket.fact (0,5,7) true]

def initialN0103 : List SFact := assumptionsN0103 ++ signsN0102

def deductionsN0103 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false))]

def signsN0103 : List SFact := (deductionsN0103.reverse.map TopDeduction.fact) ++ initialN0103

theorem traceN0103_checked : topReplay initialN0103 deductionsN0103 = some signsN0103 := by
  decide +kernel

def assumptionsN0104 : List SFact := [Bracket.fact (4,1,8) true]

def initialN0104 : List SFact := assumptionsN0104 ++ signsN0103

def deductionsN0104 : List TopDeduction := []

def signsN0104 : List SFact := (deductionsN0104.reverse.map TopDeduction.fact) ++ initialN0104

theorem traceN0104_checked : topReplay initialN0104 deductionsN0104 = some signsN0104 := by
  decide +kernel

def assumptionsN0105 : List SFact := [Bracket.fact (4,1,8) false]

def initialN0105 : List SFact := assumptionsN0105 ++ signsN0103

def deductionsN0105 : List TopDeduction := []

def signsN0105 : List SFact := (deductionsN0105.reverse.map TopDeduction.fact) ++ initialN0105

theorem traceN0105_checked : topReplay initialN0105 deductionsN0105 = some signsN0105 := by
  decide +kernel

def assumptionsN0106 : List SFact := [Bracket.fact (0,5,7) false]

def initialN0106 : List SFact := assumptionsN0106 ++ signsN0102

def deductionsN0106 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,9) false))]

def signsN0106 : List SFact := (deductionsN0106.reverse.map TopDeduction.fact) ++ initialN0106

theorem traceN0106_checked : topReplay initialN0106 deductionsN0106 = some signsN0106 := by
  decide +kernel

def assumptionsN0107 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0107 : List SFact := assumptionsN0107 ++ signsN0097

def deductionsN0107 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,7,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0107 : List SFact := (deductionsN0107.reverse.map TopDeduction.fact) ++ initialN0107

theorem traceN0107_checked : topReplay initialN0107 deductionsN0107 = some signsN0107 := by
  decide +kernel

def assumptionsN0108 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0108 : List SFact := assumptionsN0108 ++ signsN0088

def deductionsN0108 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0108 : List SFact := (deductionsN0108.reverse.map TopDeduction.fact) ++ initialN0108

theorem traceN0108_checked : topReplay initialN0108 deductionsN0108 = some signsN0108 := by
  decide +kernel

def assumptionsN0109 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0109 : List SFact := assumptionsN0109 ++ signsN0088

def deductionsN0109 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0109 : List SFact := (deductionsN0109.reverse.map TopDeduction.fact) ++ initialN0109

theorem traceN0109_checked : topReplay initialN0109 deductionsN0109 = some signsN0109 := by
  decide +kernel

def assumptionsN0110 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0110 : List SFact := assumptionsN0110 ++ signsN0088

def deductionsN0110 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨2,8,1,9,2,5⟩)]

def signsN0110 : List SFact := (deductionsN0110.reverse.map TopDeduction.fact) ++ initialN0110

theorem traceN0110_checked : topReplay initialN0110 deductionsN0110 = some signsN0110 := by
  decide +kernel

def assumptionsN0111 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0111 : List SFact := assumptionsN0111 ++ signsN0088

def deductionsN0111 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0111 : List SFact := (deductionsN0111.reverse.map TopDeduction.fact) ++ initialN0111

theorem traceN0111_checked : topReplay initialN0111 deductionsN0111 = some signsN0111 := by
  decide +kernel

def assumptionsN0112 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0112 : List SFact := assumptionsN0112 ++ signsN0088

def deductionsN0112 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨5,3,4,8,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,8,1,9,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,9,2,5⟩)]

def signsN0112 : List SFact := (deductionsN0112.reverse.map TopDeduction.fact) ++ initialN0112

theorem traceN0112_checked : topReplay initialN0112 deductionsN0112 = some signsN0112 := by
  decide +kernel

def assumptionsN0113 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0113 : List SFact := assumptionsN0113 ++ signsN0062

def deductionsN0113 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨8,5,1,6,9⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,5,1,7,9⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨9,5,1,6,8⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,5,1,7,8⟩ (Bracket.fact (9,5,7) true))]

def signsN0113 : List SFact := (deductionsN0113.reverse.map TopDeduction.fact) ++ initialN0113

theorem traceN0113_checked : topReplay initialN0113 deductionsN0113 = some signsN0113 := by
  decide +kernel

def assumptionsN0114 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0114 : List SFact := assumptionsN0114 ++ signsN0113

def deductionsN0114 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨2,3,8,9,4,2⟩)]

def signsN0114 : List SFact := (deductionsN0114.reverse.map TopDeduction.fact) ++ initialN0114

theorem traceN0114_checked : topReplay initialN0114 deductionsN0114 = some signsN0114 := by
  decide +kernel

def assumptionsN0115 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0115 : List SFact := assumptionsN0115 ++ signsN0113

def deductionsN0115 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false))]

def signsN0115 : List SFact := (deductionsN0115.reverse.map TopDeduction.fact) ++ initialN0115

theorem traceN0115_checked : topReplay initialN0115 deductionsN0115 = some signsN0115 := by
  decide +kernel

def assumptionsN0116 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0116 : List SFact := assumptionsN0116 ++ signsN0115

def deductionsN0116 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false))]

def signsN0116 : List SFact := (deductionsN0116.reverse.map TopDeduction.fact) ++ initialN0116

theorem traceN0116_checked : topReplay initialN0116 deductionsN0116 = some signsN0116 := by
  decide +kernel

def assumptionsN0117 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0117 : List SFact := assumptionsN0117 ++ signsN0115

def deductionsN0117 : List TopDeduction := []

def signsN0117 : List SFact := (deductionsN0117.reverse.map TopDeduction.fact) ++ initialN0117

theorem traceN0117_checked : topReplay initialN0117 deductionsN0117 = some signsN0117 := by
  decide +kernel

def assumptionsN0118 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0118 : List SFact := assumptionsN0118 ++ signsN0115

def deductionsN0118 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false))]

def signsN0118 : List SFact := (deductionsN0118.reverse.map TopDeduction.fact) ++ initialN0118

theorem traceN0118_checked : topReplay initialN0118 deductionsN0118 = some signsN0118 := by
  decide +kernel

def assumptionsN0119 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0119 : List SFact := assumptionsN0119 ++ signsN0115

def deductionsN0119 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨4,5,6,8,2,4⟩)]

def signsN0119 : List SFact := (deductionsN0119.reverse.map TopDeduction.fact) ++ initialN0119

theorem traceN0119_checked : topReplay initialN0119 deductionsN0119 = some signsN0119 := by
  decide +kernel

def assumptionsN0120 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0120 : List SFact := assumptionsN0120 ++ signsN0115

def deductionsN0120 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true))]

def signsN0120 : List SFact := (deductionsN0120.reverse.map TopDeduction.fact) ++ initialN0120

theorem traceN0120_checked : topReplay initialN0120 deductionsN0120 = some signsN0120 := by
  decide +kernel

def assumptionsN0121 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0121 : List SFact := assumptionsN0121 ++ signsN0115

def deductionsN0121 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨4,5,6,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,5,8,2,4⟩)]

def signsN0121 : List SFact := (deductionsN0121.reverse.map TopDeduction.fact) ++ initialN0121

theorem traceN0121_checked : topReplay initialN0121 deductionsN0121 = some signsN0121 := by
  decide +kernel

def assumptionsN0122 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0122 : List SFact := assumptionsN0122 ++ signsN0113

def deductionsN0122 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩)]

def signsN0122 : List SFact := (deductionsN0122.reverse.map TopDeduction.fact) ++ initialN0122

theorem traceN0122_checked : topReplay initialN0122 deductionsN0122 = some signsN0122 := by
  decide +kernel

def assumptionsN0123 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0123 : List SFact := assumptionsN0123 ++ signsN0113

def deductionsN0123 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0123 : List SFact := (deductionsN0123.reverse.map TopDeduction.fact) ++ initialN0123

theorem traceN0123_checked : topReplay initialN0123 deductionsN0123 = some signsN0123 := by
  decide +kernel

def assumptionsN0124 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0124 : List SFact := assumptionsN0124 ++ signsN0113

def deductionsN0124 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0124 : List SFact := (deductionsN0124.reverse.map TopDeduction.fact) ++ initialN0124

theorem traceN0124_checked : topReplay initialN0124 deductionsN0124 = some signsN0124 := by
  decide +kernel

def assumptionsN0125 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0125 : List SFact := assumptionsN0125 ++ signsN0113

def deductionsN0125 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0125 : List SFact := (deductionsN0125.reverse.map TopDeduction.fact) ++ initialN0125

theorem traceN0125_checked : topReplay initialN0125 deductionsN0125 = some signsN0125 := by
  decide +kernel

def assumptionsN0126 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0126 : List SFact := assumptionsN0126 ++ signsN0000

def deductionsN0126 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) true)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) true))]

def signsN0126 : List SFact := (deductionsN0126.reverse.map TopDeduction.fact) ++ initialN0126

theorem traceN0126_checked : topReplay initialN0126 deductionsN0126 = some signsN0126 := by
  decide +kernel

def assumptionsN0127 : List SFact := [Bracket.fact (6,8,9) true]

def initialN0127 : List SFact := assumptionsN0127 ++ signsN0126

def deductionsN0127 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,6,9⟩ (Bracket.fact (8,4,6) false)),
   .basic (.plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,5,6) false)),
   .basic (.plucker ⟨9,3,4,6,8⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,5,6,8⟩ (Bracket.fact (9,5,6) false))]

def signsN0127 : List SFact := (deductionsN0127.reverse.map TopDeduction.fact) ++ initialN0127

theorem traceN0127_checked : topReplay initialN0127 deductionsN0127 = some signsN0127 := by
  decide +kernel

def assumptionsN0128 : List SFact := [Bracket.fact (7,8,9) true]

def initialN0128 : List SFact := assumptionsN0128 ++ signsN0127

def deductionsN0128 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,4,7,9⟩ (Bracket.fact (8,4,7) false)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,5,7) false)),
   .basic (.plucker ⟨9,3,4,7,8⟩ (Bracket.fact (9,4,7) false)),
   .basic (.plucker ⟨9,3,5,7,8⟩ (Bracket.fact (9,5,7) false))]

def signsN0128 : List SFact := (deductionsN0128.reverse.map TopDeduction.fact) ++ initialN0128

theorem traceN0128_checked : topReplay initialN0128 deductionsN0128 = some signsN0128 := by
  decide +kernel

def assumptionsN0129 : List SFact := [Bracket.fact (7,8,9) false]

def initialN0129 : List SFact := assumptionsN0129 ++ signsN0127

def deductionsN0129 : List TopDeduction := []

def signsN0129 : List SFact := (deductionsN0129.reverse.map TopDeduction.fact) ++ initialN0129

theorem traceN0129_checked : topReplay initialN0129 deductionsN0129 = some signsN0129 := by
  decide +kernel

def assumptionsN0130 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0130 : List SFact := assumptionsN0130 ++ signsN0129

def deductionsN0130 : List TopDeduction :=
  [.basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) false))]

def signsN0130 : List SFact := (deductionsN0130.reverse.map TopDeduction.fact) ++ initialN0130

theorem traceN0130_checked : topReplay initialN0130 deductionsN0130 = some signsN0130 := by
  decide +kernel

def assumptionsN0131 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0131 : List SFact := assumptionsN0131 ++ signsN0130

def deductionsN0131 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩),
   .basic (.via ⟨2,3,8,9,4,2⟩),
   .basic (.via ⟨2,3,4,6,5,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0131 : List SFact := (deductionsN0131.reverse.map TopDeduction.fact) ++ initialN0131

theorem traceN0131_checked : topReplay initialN0131 deductionsN0131 = some signsN0131 := by
  decide +kernel

def assumptionsN0132 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0132 : List SFact := assumptionsN0132 ++ signsN0130

def deductionsN0132 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.via ⟨0,3,7,6,5,0⟩),
   .basic (.via ⟨0,3,8,9,5,0⟩),
   .basic (.via ⟨2,3,7,6,5,2⟩),
   .basic (.via ⟨2,3,8,9,5,2⟩)]

def signsN0132 : List SFact := (deductionsN0132.reverse.map TopDeduction.fact) ++ initialN0132

theorem traceN0132_checked : topReplay initialN0132 deductionsN0132 = some signsN0132 := by
  decide +kernel

def assumptionsN0133 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0133 : List SFact := assumptionsN0133 ++ signsN0130

def deductionsN0133 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,7,9⟩ (Bracket.fact (8,2,9) true))]

def signsN0133 : List SFact := (deductionsN0133.reverse.map TopDeduction.fact) ++ initialN0133

theorem traceN0133_checked : topReplay initialN0133 deductionsN0133 = some signsN0133 := by
  decide +kernel

def assumptionsN0134 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0134 : List SFact := assumptionsN0134 ++ signsN0130

def deductionsN0134 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0134 : List SFact := (deductionsN0134.reverse.map TopDeduction.fact) ++ initialN0134

theorem traceN0134_checked : topReplay initialN0134 deductionsN0134 = some signsN0134 := by
  decide +kernel

def assumptionsN0135 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0135 : List SFact := assumptionsN0135 ++ signsN0130

def deductionsN0135 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,3,7,6,5,0⟩),
   .basic (.via ⟨0,3,8,9,5,0⟩)]

def signsN0135 : List SFact := (deductionsN0135.reverse.map TopDeduction.fact) ++ initialN0135

theorem traceN0135_checked : topReplay initialN0135 deductionsN0135 = some signsN0135 := by
  decide +kernel

def assumptionsN0136 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0136 : List SFact := assumptionsN0136 ++ signsN0130

def deductionsN0136 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,7,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0136 : List SFact := (deductionsN0136.reverse.map TopDeduction.fact) ++ initialN0136

theorem traceN0136_checked : topReplay initialN0136 deductionsN0136 = some signsN0136 := by
  decide +kernel

def assumptionsN0137 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0137 : List SFact := assumptionsN0137 ++ signsN0130

def deductionsN0137 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0137 : List SFact := (deductionsN0137.reverse.map TopDeduction.fact) ++ initialN0137

theorem traceN0137_checked : topReplay initialN0137 deductionsN0137 = some signsN0137 := by
  decide +kernel

def assumptionsN0138 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0138 : List SFact := assumptionsN0138 ++ signsN0130

def deductionsN0138 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0138 : List SFact := (deductionsN0138.reverse.map TopDeduction.fact) ++ initialN0138

theorem traceN0138_checked : topReplay initialN0138 deductionsN0138 = some signsN0138 := by
  decide +kernel

def assumptionsN0139 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0139 : List SFact := assumptionsN0139 ++ signsN0130

def deductionsN0139 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0139 : List SFact := (deductionsN0139.reverse.map TopDeduction.fact) ++ initialN0139

theorem traceN0139_checked : topReplay initialN0139 deductionsN0139 = some signsN0139 := by
  decide +kernel

def assumptionsN0140 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0140 : List SFact := assumptionsN0140 ++ signsN0139

def deductionsN0140 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0140 : List SFact := (deductionsN0140.reverse.map TopDeduction.fact) ++ initialN0140

theorem traceN0140_checked : topReplay initialN0140 deductionsN0140 = some signsN0140 := by
  decide +kernel

def assumptionsN0141 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0141 : List SFact := assumptionsN0141 ++ signsN0139

def deductionsN0141 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,7,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0141 : List SFact := (deductionsN0141.reverse.map TopDeduction.fact) ++ initialN0141

theorem traceN0141_checked : topReplay initialN0141 deductionsN0141 = some signsN0141 := by
  decide +kernel

def assumptionsN0142 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0142 : List SFact := assumptionsN0142 ++ signsN0139

def deductionsN0142 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,7,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) false)),
   .basic (.plucker ⟨5,2,3,7,9⟩ (Bracket.fact (5,2,9) false))]

def signsN0142 : List SFact := (deductionsN0142.reverse.map TopDeduction.fact) ++ initialN0142

theorem traceN0142_checked : topReplay initialN0142 deductionsN0142 = some signsN0142 := by
  decide +kernel

def assumptionsN0143 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0143 : List SFact := assumptionsN0143 ++ signsN0129

def deductionsN0143 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩)]

def signsN0143 : List SFact := (deductionsN0143.reverse.map TopDeduction.fact) ++ initialN0143

theorem traceN0143_checked : topReplay initialN0143 deductionsN0143 = some signsN0143 := by
  decide +kernel

def assumptionsN0144 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0144 : List SFact := assumptionsN0144 ++ signsN0129

def deductionsN0144 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) false)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,8⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,8⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,8⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩)]

def signsN0144 : List SFact := (deductionsN0144.reverse.map TopDeduction.fact) ++ initialN0144

theorem traceN0144_checked : topReplay initialN0144 deductionsN0144 = some signsN0144 := by
  decide +kernel

def assumptionsN0145 : List SFact := [Bracket.fact (6,8,9) false]

def initialN0145 : List SFact := assumptionsN0145 ++ signsN0126

def deductionsN0145 : List TopDeduction :=
  [.basic (.plucker ⟨8,3,6,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0145 : List SFact := (deductionsN0145.reverse.map TopDeduction.fact) ++ initialN0145

theorem traceN0145_checked : topReplay initialN0145 deductionsN0145 = some signsN0145 := by
  decide +kernel

def assumptionsN0146 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0146 : List SFact := assumptionsN0146 ++ signsN0145

def deductionsN0146 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,4,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨2,3,8,9,4,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0146 : List SFact := (deductionsN0146.reverse.map TopDeduction.fact) ++ initialN0146

theorem traceN0146_checked : topReplay initialN0146 deductionsN0146 = some signsN0146 := by
  decide +kernel

def assumptionsN0147 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0147 : List SFact := assumptionsN0147 ++ signsN0145

def deductionsN0147 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,2,3,5,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.via ⟨0,3,8,9,5,0⟩),
   .basic (.via ⟨2,3,8,9,5,2⟩)]

def signsN0147 : List SFact := (deductionsN0147.reverse.map TopDeduction.fact) ++ initialN0147

theorem traceN0147_checked : topReplay initialN0147 deductionsN0147 = some signsN0147 := by
  decide +kernel

def assumptionsN0148 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0148 : List SFact := assumptionsN0148 ++ signsN0145

def deductionsN0148 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,6,9⟩ (Bracket.fact (8,2,9) true))]

def signsN0148 : List SFact := (deductionsN0148.reverse.map TopDeduction.fact) ++ initialN0148

theorem traceN0148_checked : topReplay initialN0148 deductionsN0148 = some signsN0148 := by
  decide +kernel

def assumptionsN0149 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0149 : List SFact := assumptionsN0149 ++ signsN0148

def deductionsN0149 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) false))]

def signsN0149 : List SFact := (deductionsN0149.reverse.map TopDeduction.fact) ++ initialN0149

theorem traceN0149_checked : topReplay initialN0149 deductionsN0149 = some signsN0149 := by
  decide +kernel

def assumptionsN0150 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0150 : List SFact := assumptionsN0150 ++ signsN0148

def deductionsN0150 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) false))]

def signsN0150 : List SFact := (deductionsN0150.reverse.map TopDeduction.fact) ++ initialN0150

theorem traceN0150_checked : topReplay initialN0150 deductionsN0150 = some signsN0150 := by
  decide +kernel

def assumptionsN0151 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0151 : List SFact := assumptionsN0151 ++ signsN0148

def deductionsN0151 : List TopDeduction := []

def signsN0151 : List SFact := (deductionsN0151.reverse.map TopDeduction.fact) ++ initialN0151

theorem traceN0151_checked : topReplay initialN0151 deductionsN0151 = some signsN0151 := by
  decide +kernel

def assumptionsN0152 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0152 : List SFact := assumptionsN0152 ++ signsN0148

def deductionsN0152 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) false))]

def signsN0152 : List SFact := (deductionsN0152.reverse.map TopDeduction.fact) ++ initialN0152

theorem traceN0152_checked : topReplay initialN0152 deductionsN0152 = some signsN0152 := by
  decide +kernel

def assumptionsN0153 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0153 : List SFact := assumptionsN0153 ++ signsN0148

def deductionsN0153 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0153 : List SFact := (deductionsN0153.reverse.map TopDeduction.fact) ++ initialN0153

theorem traceN0153_checked : topReplay initialN0153 deductionsN0153 = some signsN0153 := by
  decide +kernel

def assumptionsN0154 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0154 : List SFact := assumptionsN0154 ++ signsN0148

def deductionsN0154 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨5,1,6,8,2,5⟩)]

def signsN0154 : List SFact := (deductionsN0154.reverse.map TopDeduction.fact) ++ initialN0154

theorem traceN0154_checked : topReplay initialN0154 deductionsN0154 = some signsN0154 := by
  decide +kernel

def assumptionsN0155 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0155 : List SFact := assumptionsN0155 ++ signsN0148

def deductionsN0155 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0155 : List SFact := (deductionsN0155.reverse.map TopDeduction.fact) ++ initialN0155

theorem traceN0155_checked : topReplay initialN0155 deductionsN0155 = some signsN0155 := by
  decide +kernel

def assumptionsN0156 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0156 : List SFact := assumptionsN0156 ++ signsN0148

def deductionsN0156 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0156 : List SFact := (deductionsN0156.reverse.map TopDeduction.fact) ++ initialN0156

theorem traceN0156_checked : topReplay initialN0156 deductionsN0156 = some signsN0156 := by
  decide +kernel

def assumptionsN0157 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0157 : List SFact := assumptionsN0157 ++ signsN0148

def deductionsN0157 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,8,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,8,2,5⟩)]

def signsN0157 : List SFact := (deductionsN0157.reverse.map TopDeduction.fact) ++ initialN0157

theorem traceN0157_checked : topReplay initialN0157 deductionsN0157 = some signsN0157 := by
  decide +kernel

def assumptionsN0158 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0158 : List SFact := assumptionsN0158 ++ signsN0145

def deductionsN0158 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,8,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0158 : List SFact := (deductionsN0158.reverse.map TopDeduction.fact) ++ initialN0158

theorem traceN0158_checked : topReplay initialN0158 deductionsN0158 = some signsN0158 := by
  decide +kernel

def assumptionsN0159 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0159 : List SFact := assumptionsN0159 ++ signsN0145

def deductionsN0159 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,3,8,9,5,0⟩),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0159 : List SFact := (deductionsN0159.reverse.map TopDeduction.fact) ++ initialN0159

theorem traceN0159_checked : topReplay initialN0159 deductionsN0159 = some signsN0159 := by
  decide +kernel

def assumptionsN0160 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0160 : List SFact := assumptionsN0160 ++ signsN0145

def deductionsN0160 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,6,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩)]

def signsN0160 : List SFact := (deductionsN0160.reverse.map TopDeduction.fact) ++ initialN0160

theorem traceN0160_checked : topReplay initialN0160 deductionsN0160 = some signsN0160 := by
  decide +kernel

def assumptionsN0161 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0161 : List SFact := assumptionsN0161 ++ signsN0145

def deductionsN0161 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true))]

def signsN0161 : List SFact := (deductionsN0161.reverse.map TopDeduction.fact) ++ initialN0161

theorem traceN0161_checked : topReplay initialN0161 deductionsN0161 = some signsN0161 := by
  decide +kernel

def assumptionsN0162 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0162 : List SFact := assumptionsN0162 ++ signsN0145

def deductionsN0162 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨5,3,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,3,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0162 : List SFact := (deductionsN0162.reverse.map TopDeduction.fact) ++ initialN0162

theorem traceN0162_checked : topReplay initialN0162 deductionsN0162 = some signsN0162 := by
  decide +kernel

def assumptionsN0163 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0163 : List SFact := assumptionsN0163 ++ signsN0145

def deductionsN0163 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,0,3,8,9⟩ (Bracket.fact (6,0,9) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨6,2,3,8,9⟩ (Bracket.fact (6,2,9) true)),
   .basic (.plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,0,9) true)),
   .basic (.plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,2,9) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩)]

def signsN0163 : List SFact := (deductionsN0163.reverse.map TopDeduction.fact) ++ initialN0163

theorem traceN0163_checked : topReplay initialN0163 deductionsN0163 = some signsN0163 := by
  decide +kernel

def assumptionsN0164 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false]

def initialN0164 : List SFact := assumptionsN0164 ++ signsN0000

def deductionsN0164 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,0,5,1,9⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,2,5,1,9⟩ (Bracket.fact (8,2,5) false)),
   .basic (.plucker ⟨8,3,4,5,9⟩ (Bracket.fact (8,3,5) false)),
   .basic (.plucker ⟨8,3,5,1,6⟩ (Bracket.fact (8,5,6) true)),
   .basic (.plucker ⟨8,3,5,1,7⟩ (Bracket.fact (8,5,7) true)),
   .basic (.plucker ⟨8,3,5,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,5,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,5,1,8⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,8⟩ (Bracket.fact (9,2,5) false)),
   .basic (.plucker ⟨9,3,4,5,8⟩ (Bracket.fact (9,3,5) false)),
   .basic (.plucker ⟨9,3,5,1,6⟩ (Bracket.fact (9,5,6) true)),
   .basic (.plucker ⟨9,3,5,1,7⟩ (Bracket.fact (9,5,7) true))]

def signsN0164 : List SFact := (deductionsN0164.reverse.map TopDeduction.fact) ++ initialN0164

theorem traceN0164_checked : topReplay initialN0164 deductionsN0164 = some signsN0164 := by
  decide +kernel

def assumptionsN0165 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0165 : List SFact := assumptionsN0165 ++ signsN0164

def deductionsN0165 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,6,8⟩ (Bracket.fact (0,5,6) false)),
   .basic (.plucker ⟨2,0,5,6,8⟩ (Bracket.fact (2,5,6) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨3,4,6,9,4,2⟩)]

def signsN0165 : List SFact := (deductionsN0165.reverse.map TopDeduction.fact) ++ initialN0165

theorem traceN0165_checked : topReplay initialN0165 deductionsN0165 = some signsN0165 := by
  decide +kernel

def assumptionsN0166 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0166 : List SFact := assumptionsN0166 ++ signsN0164

def deductionsN0166 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,6,8⟩ (Bracket.fact (0,5,6) false)),
   .basic (.plucker ⟨2,0,5,6,8⟩ (Bracket.fact (2,5,6) false))]

def signsN0166 : List SFact := (deductionsN0166.reverse.map TopDeduction.fact) ++ initialN0166

theorem traceN0166_checked : topReplay initialN0166 deductionsN0166 = some signsN0166 := by
  decide +kernel

def assumptionsN0167 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0167 : List SFact := assumptionsN0167 ++ signsN0166

def deductionsN0167 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false))]

def signsN0167 : List SFact := (deductionsN0167.reverse.map TopDeduction.fact) ++ initialN0167

theorem traceN0167_checked : topReplay initialN0167 deductionsN0167 = some signsN0167 := by
  decide +kernel

def assumptionsN0168 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0168 : List SFact := assumptionsN0168 ++ signsN0167

def deductionsN0168 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true))]

def signsN0168 : List SFact := (deductionsN0168.reverse.map TopDeduction.fact) ++ initialN0168

theorem traceN0168_checked : topReplay initialN0168 deductionsN0168 = some signsN0168 := by
  decide +kernel

def assumptionsN0169 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0169 : List SFact := assumptionsN0169 ++ signsN0167

def deductionsN0169 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true))]

def signsN0169 : List SFact := (deductionsN0169.reverse.map TopDeduction.fact) ++ initialN0169

theorem traceN0169_checked : topReplay initialN0169 deductionsN0169 = some signsN0169 := by
  decide +kernel

def assumptionsN0170 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0170 : List SFact := assumptionsN0170 ++ signsN0167

def deductionsN0170 : List TopDeduction := []

def signsN0170 : List SFact := (deductionsN0170.reverse.map TopDeduction.fact) ++ initialN0170

theorem traceN0170_checked : topReplay initialN0170 deductionsN0170 = some signsN0170 := by
  decide +kernel

def assumptionsN0171 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0171 : List SFact := assumptionsN0171 ++ signsN0170

def deductionsN0171 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false))]

def signsN0171 : List SFact := (deductionsN0171.reverse.map TopDeduction.fact) ++ initialN0171

theorem traceN0171_checked : topReplay initialN0171 deductionsN0171 = some signsN0171 := by
  decide +kernel

def assumptionsN0172 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0172 : List SFact := assumptionsN0172 ++ signsN0170

def deductionsN0172 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨2,0,5,7,8⟩ (Bracket.fact (2,5,7) false))]

def signsN0172 : List SFact := (deductionsN0172.reverse.map TopDeduction.fact) ++ initialN0172

theorem traceN0172_checked : topReplay initialN0172 deductionsN0172 = some signsN0172 := by
  decide +kernel

def assumptionsN0173 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0173 : List SFact := assumptionsN0173 ++ signsN0170

def deductionsN0173 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false))]

def signsN0173 : List SFact := (deductionsN0173.reverse.map TopDeduction.fact) ++ initialN0173

theorem traceN0173_checked : topReplay initialN0173 deductionsN0173 = some signsN0173 := by
  decide +kernel

def assumptionsN0174 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0174 : List SFact := assumptionsN0174 ++ signsN0170

def deductionsN0174 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0174 : List SFact := (deductionsN0174.reverse.map TopDeduction.fact) ++ initialN0174

theorem traceN0174_checked : topReplay initialN0174 deductionsN0174 = some signsN0174 := by
  decide +kernel

def assumptionsN0175 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0175 : List SFact := assumptionsN0175 ++ signsN0170

def deductionsN0175 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true))]

def signsN0175 : List SFact := (deductionsN0175.reverse.map TopDeduction.fact) ++ initialN0175

theorem traceN0175_checked : topReplay initialN0175 deductionsN0175 = some signsN0175 := by
  decide +kernel

def assumptionsN0176 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0176 : List SFact := assumptionsN0176 ++ signsN0170

def deductionsN0176 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0176 : List SFact := (deductionsN0176.reverse.map TopDeduction.fact) ++ initialN0176

theorem traceN0176_checked : topReplay initialN0176 deductionsN0176 = some signsN0176 := by
  decide +kernel

def assumptionsN0177 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0177 : List SFact := assumptionsN0177 ++ signsN0166

def deductionsN0177 : List TopDeduction := []

def signsN0177 : List SFact := (deductionsN0177.reverse.map TopDeduction.fact) ++ initialN0177

theorem traceN0177_checked : topReplay initialN0177 deductionsN0177 = some signsN0177 := by
  decide +kernel

def assumptionsN0178 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0178 : List SFact := assumptionsN0178 ++ signsN0166

def deductionsN0178 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false))]

def signsN0178 : List SFact := (deductionsN0178.reverse.map TopDeduction.fact) ++ initialN0178

theorem traceN0178_checked : topReplay initialN0178 deductionsN0178 = some signsN0178 := by
  decide +kernel

def assumptionsN0179 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0179 : List SFact := assumptionsN0179 ++ signsN0166

def deductionsN0179 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨4,5,6,8,2,4⟩)]

def signsN0179 : List SFact := (deductionsN0179.reverse.map TopDeduction.fact) ++ initialN0179

theorem traceN0179_checked : topReplay initialN0179 deductionsN0179 = some signsN0179 := by
  decide +kernel

def assumptionsN0180 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0180 : List SFact := assumptionsN0180 ++ signsN0166

def deductionsN0180 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true))]

def signsN0180 : List SFact := (deductionsN0180.reverse.map TopDeduction.fact) ++ initialN0180

theorem traceN0180_checked : topReplay initialN0180 deductionsN0180 = some signsN0180 := by
  decide +kernel

def assumptionsN0181 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0181 : List SFact := assumptionsN0181 ++ signsN0166

def deductionsN0181 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨4,5,6,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,5,8,2,4⟩)]

def signsN0181 : List SFact := (deductionsN0181.reverse.map TopDeduction.fact) ++ initialN0181

theorem traceN0181_checked : topReplay initialN0181 deductionsN0181 = some signsN0181 := by
  decide +kernel

def assumptionsN0182 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0182 : List SFact := assumptionsN0182 ++ signsN0164

def deductionsN0182 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,6,8⟩ (Bracket.fact (0,5,6) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩)]

def signsN0182 : List SFact := (deductionsN0182.reverse.map TopDeduction.fact) ++ initialN0182

theorem traceN0182_checked : topReplay initialN0182 deductionsN0182 = some signsN0182 := by
  decide +kernel

def assumptionsN0183 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0183 : List SFact := assumptionsN0183 ++ signsN0164

def deductionsN0183 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,6,8⟩ (Bracket.fact (0,5,6) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0183 : List SFact := (deductionsN0183.reverse.map TopDeduction.fact) ++ initialN0183

theorem traceN0183_checked : topReplay initialN0183 deductionsN0183 = some signsN0183 := by
  decide +kernel

def assumptionsN0184 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0184 : List SFact := assumptionsN0184 ++ signsN0164

def deductionsN0184 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true))]

def signsN0184 : List SFact := (deductionsN0184.reverse.map TopDeduction.fact) ++ initialN0184

theorem traceN0184_checked : topReplay initialN0184 deductionsN0184 = some signsN0184 := by
  decide +kernel

def assumptionsN0185 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0185 : List SFact := assumptionsN0185 ++ signsN0164

def deductionsN0185 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0185 : List SFact := (deductionsN0185.reverse.map TopDeduction.fact) ++ initialN0185

theorem traceN0185_checked : topReplay initialN0185 deductionsN0185 = some signsN0185 := by
  decide +kernel

def assumptionsN0186 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def initialN0186 : List SFact := assumptionsN0186 ++ signsN0000

def deductionsN0186 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true))]

def signsN0186 : List SFact := (deductionsN0186.reverse.map TopDeduction.fact) ++ initialN0186

theorem traceN0186_checked : topReplay initialN0186 deductionsN0186 = some signsN0186 := by
  decide +kernel

def assumptionsN0187 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0187 : List SFact := assumptionsN0187 ++ signsN0186

def deductionsN0187 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,4,5,1⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨3,4,6,9,4,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0187 : List SFact := (deductionsN0187.reverse.map TopDeduction.fact) ++ initialN0187

theorem traceN0187_checked : topReplay initialN0187 deductionsN0187 = some signsN0187 := by
  decide +kernel

def assumptionsN0188 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0188 : List SFact := assumptionsN0188 ++ signsN0186

def deductionsN0188 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,5,1,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0188 : List SFact := (deductionsN0188.reverse.map TopDeduction.fact) ++ initialN0188

theorem traceN0188_checked : topReplay initialN0188 deductionsN0188 = some signsN0188 := by
  decide +kernel

def assumptionsN0189 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0189 : List SFact := assumptionsN0189 ++ signsN0188

def deductionsN0189 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false))]

def signsN0189 : List SFact := (deductionsN0189.reverse.map TopDeduction.fact) ++ initialN0189

theorem traceN0189_checked : topReplay initialN0189 deductionsN0189 = some signsN0189 := by
  decide +kernel

def assumptionsN0190 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0190 : List SFact := assumptionsN0190 ++ signsN0188

def deductionsN0190 : List TopDeduction := []

def signsN0190 : List SFact := (deductionsN0190.reverse.map TopDeduction.fact) ++ initialN0190

theorem traceN0190_checked : topReplay initialN0190 deductionsN0190 = some signsN0190 := by
  decide +kernel

def assumptionsN0191 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0191 : List SFact := assumptionsN0191 ++ signsN0188

def deductionsN0191 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false))]

def signsN0191 : List SFact := (deductionsN0191.reverse.map TopDeduction.fact) ++ initialN0191

theorem traceN0191_checked : topReplay initialN0191 deductionsN0191 = some signsN0191 := by
  decide +kernel

def assumptionsN0192 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0192 : List SFact := assumptionsN0192 ++ signsN0188

def deductionsN0192 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,9,5,8,2,4⟩)]

def signsN0192 : List SFact := (deductionsN0192.reverse.map TopDeduction.fact) ++ initialN0192

theorem traceN0192_checked : topReplay initialN0192 deductionsN0192 = some signsN0192 := by
  decide +kernel

def assumptionsN0193 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0193 : List SFact := assumptionsN0193 ++ signsN0188

def deductionsN0193 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true))]

def signsN0193 : List SFact := (deductionsN0193.reverse.map TopDeduction.fact) ++ initialN0193

theorem traceN0193_checked : topReplay initialN0193 deductionsN0193 = some signsN0193 := by
  decide +kernel

def assumptionsN0194 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0194 : List SFact := assumptionsN0194 ++ signsN0188

def deductionsN0194 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,9,5,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,4,5,8,2,4⟩)]

def signsN0194 : List SFact := (deductionsN0194.reverse.map TopDeduction.fact) ++ initialN0194

theorem traceN0194_checked : topReplay initialN0194 deductionsN0194 = some signsN0194 := by
  decide +kernel

def assumptionsN0195 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0195 : List SFact := assumptionsN0195 ++ signsN0186

def deductionsN0195 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0195 : List SFact := (deductionsN0195.reverse.map TopDeduction.fact) ++ initialN0195

theorem traceN0195_checked : topReplay initialN0195 deductionsN0195 = some signsN0195 := by
  decide +kernel

def assumptionsN0196 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0196 : List SFact := assumptionsN0196 ++ signsN0195

def deductionsN0196 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) false)),
   .basic (.plucker ⟨9,2,4,5,1⟩ (Bracket.fact (9,2,5) false))]

def signsN0196 : List SFact := (deductionsN0196.reverse.map TopDeduction.fact) ++ initialN0196

theorem traceN0196_checked : topReplay initialN0196 deductionsN0196 = some signsN0196 := by
  decide +kernel

def assumptionsN0197 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0197 : List SFact := assumptionsN0197 ++ signsN0196

def deductionsN0197 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,4,7,9⟩ (Bracket.fact (2,4,7) false)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true))]

def signsN0197 : List SFact := (deductionsN0197.reverse.map TopDeduction.fact) ++ initialN0197

theorem traceN0197_checked : topReplay initialN0197 deductionsN0197 = some signsN0197 := by
  decide +kernel

def assumptionsN0198 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0198 : List SFact := assumptionsN0198 ++ signsN0196

def deductionsN0198 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,7,9⟩ (Bracket.fact (0,4,7) false)),
   .basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true))]

def signsN0198 : List SFact := (deductionsN0198.reverse.map TopDeduction.fact) ++ initialN0198

theorem traceN0198_checked : topReplay initialN0198 deductionsN0198 = some signsN0198 := by
  decide +kernel

def assumptionsN0199 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0199 : List SFact := assumptionsN0199 ++ signsN0196

def deductionsN0199 : List TopDeduction := []

def signsN0199 : List SFact := (deductionsN0199.reverse.map TopDeduction.fact) ++ initialN0199

theorem traceN0199_checked : topReplay initialN0199 deductionsN0199 = some signsN0199 := by
  decide +kernel

def assumptionsN0200 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0200 : List SFact := assumptionsN0200 ++ signsN0199

def deductionsN0200 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0200 : List SFact := (deductionsN0200.reverse.map TopDeduction.fact) ++ initialN0200

theorem traceN0200_checked : topReplay initialN0200 deductionsN0200 = some signsN0200 := by
  decide +kernel

def assumptionsN0201 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0201 : List SFact := assumptionsN0201 ++ signsN0199

def deductionsN0201 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0201 : List SFact := (deductionsN0201.reverse.map TopDeduction.fact) ++ initialN0201

theorem traceN0201_checked : topReplay initialN0201 deductionsN0201 = some signsN0201 := by
  decide +kernel

def assumptionsN0202 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0202 : List SFact := assumptionsN0202 ++ signsN0199

def deductionsN0202 : List TopDeduction := []

def signsN0202 : List SFact := (deductionsN0202.reverse.map TopDeduction.fact) ++ initialN0202

theorem traceN0202_checked : topReplay initialN0202 deductionsN0202 = some signsN0202 := by
  decide +kernel

def assumptionsN0203 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0203 : List SFact := assumptionsN0203 ++ signsN0199

def deductionsN0203 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false))]

def signsN0203 : List SFact := (deductionsN0203.reverse.map TopDeduction.fact) ++ initialN0203

theorem traceN0203_checked : topReplay initialN0203 deductionsN0203 = some signsN0203 := by
  decide +kernel

def assumptionsN0204 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0204 : List SFact := assumptionsN0204 ++ signsN0199

def deductionsN0204 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0204 : List SFact := (deductionsN0204.reverse.map TopDeduction.fact) ++ initialN0204

theorem traceN0204_checked : topReplay initialN0204 deductionsN0204 = some signsN0204 := by
  decide +kernel

def assumptionsN0205 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0205 : List SFact := assumptionsN0205 ++ signsN0199

def deductionsN0205 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0205 : List SFact := (deductionsN0205.reverse.map TopDeduction.fact) ++ initialN0205

theorem traceN0205_checked : topReplay initialN0205 deductionsN0205 = some signsN0205 := by
  decide +kernel

def assumptionsN0206 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0206 : List SFact := assumptionsN0206 ++ signsN0199

def deductionsN0206 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true))]

def signsN0206 : List SFact := (deductionsN0206.reverse.map TopDeduction.fact) ++ initialN0206

theorem traceN0206_checked : topReplay initialN0206 deductionsN0206 = some signsN0206 := by
  decide +kernel

def assumptionsN0207 : List SFact := [Bracket.fact (0,4,7) true]

def initialN0207 : List SFact := assumptionsN0207 ++ signsN0206

def deductionsN0207 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,2,3,7⟩ (Bracket.fact (4,2,7) false))]

def signsN0207 : List SFact := (deductionsN0207.reverse.map TopDeduction.fact) ++ initialN0207

theorem traceN0207_checked : topReplay initialN0207 deductionsN0207 = some signsN0207 := by
  decide +kernel

def assumptionsN0208 : List SFact := [Bracket.fact (0,5,7) true]

def initialN0208 : List SFact := assumptionsN0208 ++ signsN0207

def deductionsN0208 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false))]

def signsN0208 : List SFact := (deductionsN0208.reverse.map TopDeduction.fact) ++ initialN0208

theorem traceN0208_checked : topReplay initialN0208 deductionsN0208 = some signsN0208 := by
  decide +kernel

def assumptionsN0209 : List SFact := [Bracket.fact (0,4,8) true]

def initialN0209 : List SFact := assumptionsN0209 ++ signsN0208

def deductionsN0209 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,2,3,8⟩ (Bracket.fact (4,2,8) false))]

def signsN0209 : List SFact := (deductionsN0209.reverse.map TopDeduction.fact) ++ initialN0209

theorem traceN0209_checked : topReplay initialN0209 deductionsN0209 = some signsN0209 := by
  decide +kernel

def assumptionsN0210 : List SFact := [Bracket.fact (0,4,8) false]

def initialN0210 : List SFact := assumptionsN0210 ++ signsN0208

def deductionsN0210 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,5,8⟩ (Bracket.fact (0,5,8) false))]

def signsN0210 : List SFact := (deductionsN0210.reverse.map TopDeduction.fact) ++ initialN0210

theorem traceN0210_checked : topReplay initialN0210 deductionsN0210 = some signsN0210 := by
  decide +kernel

def assumptionsN0211 : List SFact := [Bracket.fact (0,5,7) false]

def initialN0211 : List SFact := assumptionsN0211 ++ signsN0207

def deductionsN0211 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false))]

def signsN0211 : List SFact := (deductionsN0211.reverse.map TopDeduction.fact) ++ initialN0211

theorem traceN0211_checked : topReplay initialN0211 deductionsN0211 = some signsN0211 := by
  decide +kernel

def assumptionsN0212 : List SFact := [Bracket.fact (0,4,7) false]

def initialN0212 : List SFact := assumptionsN0212 ++ signsN0206

def deductionsN0212 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,5,7⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,4,7,8⟩ (Bracket.fact (0,4,8) false)),
   .basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false))]

def signsN0212 : List SFact := (deductionsN0212.reverse.map TopDeduction.fact) ++ initialN0212

theorem traceN0212_checked : topReplay initialN0212 deductionsN0212 = some signsN0212 := by
  decide +kernel

def assumptionsN0213 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0213 : List SFact := assumptionsN0213 ++ signsN0199

def deductionsN0213 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0213 : List SFact := (deductionsN0213.reverse.map TopDeduction.fact) ++ initialN0213

theorem traceN0213_checked : topReplay initialN0213 deductionsN0213 = some signsN0213 := by
  decide +kernel

def assumptionsN0214 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0214 : List SFact := assumptionsN0214 ++ signsN0199

def deductionsN0214 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0214 : List SFact := (deductionsN0214.reverse.map TopDeduction.fact) ++ initialN0214

theorem traceN0214_checked : topReplay initialN0214 deductionsN0214 = some signsN0214 := by
  decide +kernel

def assumptionsN0215 : List SFact := [Bracket.fact (4,1,8) true]

def initialN0215 : List SFact := assumptionsN0215 ++ signsN0214

def deductionsN0215 : List TopDeduction := []

def signsN0215 : List SFact := (deductionsN0215.reverse.map TopDeduction.fact) ++ initialN0215

theorem traceN0215_checked : topReplay initialN0215 deductionsN0215 = some signsN0215 := by
  decide +kernel

def assumptionsN0216 : List SFact := [Bracket.fact (4,1,8) false]

def initialN0216 : List SFact := assumptionsN0216 ++ signsN0214

def deductionsN0216 : List TopDeduction := []

def signsN0216 : List SFact := (deductionsN0216.reverse.map TopDeduction.fact) ++ initialN0216

theorem traceN0216_checked : topReplay initialN0216 deductionsN0216 = some signsN0216 := by
  decide +kernel

def assumptionsN0217 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0217 : List SFact := assumptionsN0217 ++ signsN0195

def deductionsN0217 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,5,1,6⟩ (Bracket.fact (9,2,5) false))]

def signsN0217 : List SFact := (deductionsN0217.reverse.map TopDeduction.fact) ++ initialN0217

theorem traceN0217_checked : topReplay initialN0217 deductionsN0217 = some signsN0217 := by
  decide +kernel

def assumptionsN0218 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0218 : List SFact := assumptionsN0218 ++ signsN0217

def deductionsN0218 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)),
   .basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩)]

def signsN0218 : List SFact := (deductionsN0218.reverse.map TopDeduction.fact) ++ initialN0218

theorem traceN0218_checked : topReplay initialN0218 deductionsN0218 = some signsN0218 := by
  decide +kernel

def assumptionsN0219 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0219 : List SFact := assumptionsN0219 ++ signsN0217

def deductionsN0219 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨2,0,5,7,9⟩ (Bracket.fact (2,5,7) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,8) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false))]

def signsN0219 : List SFact := (deductionsN0219.reverse.map TopDeduction.fact) ++ initialN0219

theorem traceN0219_checked : topReplay initialN0219 deductionsN0219 = some signsN0219 := by
  decide +kernel

def assumptionsN0220 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0220 : List SFact := assumptionsN0220 ++ signsN0217

def deductionsN0220 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩)]

def signsN0220 : List SFact := (deductionsN0220.reverse.map TopDeduction.fact) ++ initialN0220

theorem traceN0220_checked : topReplay initialN0220 deductionsN0220 = some signsN0220 := by
  decide +kernel

def assumptionsN0221 : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0221 : List SFact := assumptionsN0221 ++ signsN0217

def deductionsN0221 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,9⟩ (Bracket.fact (0,5,7) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,8) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨5,1,9,8,2,4⟩)]

def signsN0221 : List SFact := (deductionsN0221.reverse.map TopDeduction.fact) ++ initialN0221

theorem traceN0221_checked : topReplay initialN0221 deductionsN0221 = some signsN0221 := by
  decide +kernel

def assumptionsN0222 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0222 : List SFact := assumptionsN0222 ++ signsN0217

def deductionsN0222 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0222 : List SFact := (deductionsN0222.reverse.map TopDeduction.fact) ++ initialN0222

theorem traceN0222_checked : topReplay initialN0222 deductionsN0222 = some signsN0222 := by
  decide +kernel

def assumptionsN0223 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0223 : List SFact := assumptionsN0223 ++ signsN0222

def deductionsN0223 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨3,4,7,9,4,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩),
   .basic (.via ⟨3,4,7,9,4,2⟩)]

def signsN0223 : List SFact := (deductionsN0223.reverse.map TopDeduction.fact) ++ initialN0223

theorem traceN0223_checked : topReplay initialN0223 deductionsN0223 = some signsN0223 := by
  decide +kernel

def assumptionsN0224 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0224 : List SFact := assumptionsN0224 ++ signsN0222

def deductionsN0224 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0224 : List SFact := (deductionsN0224.reverse.map TopDeduction.fact) ++ initialN0224

theorem traceN0224_checked : topReplay initialN0224 deductionsN0224 = some signsN0224 := by
  decide +kernel

def assumptionsN0225 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0225 : List SFact := assumptionsN0225 ++ signsN0222

def deductionsN0225 : List TopDeduction := []

def signsN0225 : List SFact := (deductionsN0225.reverse.map TopDeduction.fact) ++ initialN0225

theorem traceN0225_checked : topReplay initialN0225 deductionsN0225 = some signsN0225 := by
  decide +kernel

def assumptionsN0226 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0226 : List SFact := assumptionsN0226 ++ signsN0222

def deductionsN0226 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨3,4,7,9,4,0⟩)]

def signsN0226 : List SFact := (deductionsN0226.reverse.map TopDeduction.fact) ++ initialN0226

theorem traceN0226_checked : topReplay initialN0226 deductionsN0226 = some signsN0226 := by
  decide +kernel

def assumptionsN0227 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0227 : List SFact := assumptionsN0227 ++ signsN0222

def deductionsN0227 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0227 : List SFact := (deductionsN0227.reverse.map TopDeduction.fact) ++ initialN0227

theorem traceN0227_checked : topReplay initialN0227 deductionsN0227 = some signsN0227 := by
  decide +kernel

def assumptionsN0228 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0228 : List SFact := assumptionsN0228 ++ signsN0222

def deductionsN0228 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0228 : List SFact := (deductionsN0228.reverse.map TopDeduction.fact) ++ initialN0228

theorem traceN0228_checked : topReplay initialN0228 deductionsN0228 = some signsN0228 := by
  decide +kernel

def assumptionsN0229 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0229 : List SFact := assumptionsN0229 ++ signsN0222

def deductionsN0229 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true))]

def signsN0229 : List SFact := (deductionsN0229.reverse.map TopDeduction.fact) ++ initialN0229

theorem traceN0229_checked : topReplay initialN0229 deductionsN0229 = some signsN0229 := by
  decide +kernel

def assumptionsN0230 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0230 : List SFact := assumptionsN0230 ++ signsN0222

def deductionsN0230 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0230 : List SFact := (deductionsN0230.reverse.map TopDeduction.fact) ++ initialN0230

theorem traceN0230_checked : topReplay initialN0230 deductionsN0230 = some signsN0230 := by
  decide +kernel

def assumptionsN0231 : List SFact := [Bracket.fact (0,4,6) true]

def initialN0231 : List SFact := assumptionsN0231 ++ signsN0230

def deductionsN0231 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,9) true)),
   .basic (.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)),
   .basic (.plucker ⟨4,0,2,3,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0231 : List SFact := (deductionsN0231.reverse.map TopDeduction.fact) ++ initialN0231

theorem traceN0231_checked : topReplay initialN0231 deductionsN0231 = some signsN0231 := by
  decide +kernel

def assumptionsN0232 : List SFact := [Bracket.fact (0,4,6) false]

def initialN0232 : List SFact := assumptionsN0232 ++ signsN0230

def deductionsN0232 : List TopDeduction := []

def signsN0232 : List SFact := (deductionsN0232.reverse.map TopDeduction.fact) ++ initialN0232

theorem traceN0232_checked : topReplay initialN0232 deductionsN0232 = some signsN0232 := by
  decide +kernel

def assumptionsN0233 : List SFact := [Bracket.fact (2,4,6) true]

def initialN0233 : List SFact := assumptionsN0233 ++ signsN0232

def deductionsN0233 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,9) true))]

def signsN0233 : List SFact := (deductionsN0233.reverse.map TopDeduction.fact) ++ initialN0233

theorem traceN0233_checked : topReplay initialN0233 deductionsN0233 = some signsN0233 := by
  decide +kernel

def assumptionsN0234 : List SFact := [Bracket.fact (2,4,6) false]

def initialN0234 : List SFact := assumptionsN0234 ++ signsN0232

def deductionsN0234 : List TopDeduction := []

def signsN0234 : List SFact := (deductionsN0234.reverse.map TopDeduction.fact) ++ initialN0234

theorem traceN0234_checked : topReplay initialN0234 deductionsN0234 = some signsN0234 := by
  decide +kernel

def assumptionsN0235 : List SFact := [Bracket.fact (0,5,7) true]

def initialN0235 : List SFact := assumptionsN0235 ++ signsN0234

def deductionsN0235 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,2,3,7⟩ (Bracket.fact (5,2,7) false))]

def signsN0235 : List SFact := (deductionsN0235.reverse.map TopDeduction.fact) ++ initialN0235

theorem traceN0235_checked : topReplay initialN0235 deductionsN0235 = some signsN0235 := by
  decide +kernel

def assumptionsN0236 : List SFact := [Bracket.fact (0,5,8) true]

def initialN0236 : List SFact := assumptionsN0236 ++ signsN0235

def deductionsN0236 : List TopDeduction :=
  [.basic (.plucker ⟨5,0,2,3,8⟩ (Bracket.fact (5,2,8) false))]

def signsN0236 : List SFact := (deductionsN0236.reverse.map TopDeduction.fact) ++ initialN0236

theorem traceN0236_checked : topReplay initialN0236 deductionsN0236 = some signsN0236 := by
  decide +kernel

def assumptionsN0237 : List SFact := [Bracket.fact (0,5,8) false]

def initialN0237 : List SFact := assumptionsN0237 ++ signsN0235

def deductionsN0237 : List TopDeduction := []

def signsN0237 : List SFact := (deductionsN0237.reverse.map TopDeduction.fact) ++ initialN0237

theorem traceN0237_checked : topReplay initialN0237 deductionsN0237 = some signsN0237 := by
  decide +kernel

def assumptionsN0238 : List SFact := [Bracket.fact (2,5,8) true]

def initialN0238 : List SFact := assumptionsN0238 ++ signsN0237

def deductionsN0238 : List TopDeduction := []

def signsN0238 : List SFact := (deductionsN0238.reverse.map TopDeduction.fact) ++ initialN0238

theorem traceN0238_checked : topReplay initialN0238 deductionsN0238 = some signsN0238 := by
  decide +kernel

def assumptionsN0239 : List SFact := [Bracket.fact (2,5,8) false]

def initialN0239 : List SFact := assumptionsN0239 ++ signsN0237

def deductionsN0239 : List TopDeduction := []

def signsN0239 : List SFact := (deductionsN0239.reverse.map TopDeduction.fact) ++ initialN0239

theorem traceN0239_checked : topReplay initialN0239 deductionsN0239 = some signsN0239 := by
  decide +kernel

def assumptionsN0240 : List SFact := [Bracket.fact (0,5,7) false]

def initialN0240 : List SFact := assumptionsN0240 ++ signsN0234

def deductionsN0240 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,5,7,8⟩ (Bracket.fact (0,5,8) false))]

def signsN0240 : List SFact := (deductionsN0240.reverse.map TopDeduction.fact) ++ initialN0240

theorem traceN0240_checked : topReplay initialN0240 deductionsN0240 = some signsN0240 := by
  decide +kernel

def assumptionsN0241 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0241 : List SFact := assumptionsN0241 ++ signsN0222

def deductionsN0241 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0241 : List SFact := (deductionsN0241.reverse.map TopDeduction.fact) ++ initialN0241

theorem traceN0241_checked : topReplay initialN0241 deductionsN0241 = some signsN0241 := by
  decide +kernel

def assumptionsN0242 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0242 : List SFact := assumptionsN0242 ++ signsN0217

def deductionsN0242 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,8) false)),
   .basic (.plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,7⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,7⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨5,1,9,8,0,4⟩),
   .basic (.via ⟨5,1,9,8,2,4⟩)]

def signsN0242 : List SFact := (deductionsN0242.reverse.map TopDeduction.fact) ++ initialN0242

theorem traceN0242_checked : topReplay initialN0242 deductionsN0242 = some signsN0242 := by
  decide +kernel

def assumptionsN0243 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0243 : List SFact := assumptionsN0243 ++ signsN0242

def deductionsN0243 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false))]

def signsN0243 : List SFact := (deductionsN0243.reverse.map TopDeduction.fact) ++ initialN0243

theorem traceN0243_checked : topReplay initialN0243 deductionsN0243 = some signsN0243 := by
  decide +kernel

def assumptionsN0244 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0244 : List SFact := assumptionsN0244 ++ signsN0242

def deductionsN0244 : List TopDeduction := []

def signsN0244 : List SFact := (deductionsN0244.reverse.map TopDeduction.fact) ++ initialN0244

theorem traceN0244_checked : topReplay initialN0244 deductionsN0244 = some signsN0244 := by
  decide +kernel

def assumptionsN0245 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0245 : List SFact := assumptionsN0245 ++ signsN0242

def deductionsN0245 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false))]

def signsN0245 : List SFact := (deductionsN0245.reverse.map TopDeduction.fact) ++ initialN0245

theorem traceN0245_checked : topReplay initialN0245 deductionsN0245 = some signsN0245 := by
  decide +kernel

def assumptionsN0246 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0246 : List SFact := assumptionsN0246 ++ signsN0242

def deductionsN0246 : List TopDeduction :=
  [.basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0246 : List SFact := (deductionsN0246.reverse.map TopDeduction.fact) ++ initialN0246

theorem traceN0246_checked : topReplay initialN0246 deductionsN0246 = some signsN0246 := by
  decide +kernel

def assumptionsN0247 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0247 : List SFact := assumptionsN0247 ++ signsN0242

def deductionsN0247 : List TopDeduction := []

def signsN0247 : List SFact := (deductionsN0247.reverse.map TopDeduction.fact) ++ initialN0247

theorem traceN0247_checked : topReplay initialN0247 deductionsN0247 = some signsN0247 := by
  decide +kernel

def assumptionsN0248 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0248 : List SFact := assumptionsN0248 ++ signsN0242

def deductionsN0248 : List TopDeduction :=
  [.basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0248 : List SFact := (deductionsN0248.reverse.map TopDeduction.fact) ++ initialN0248

theorem traceN0248_checked : topReplay initialN0248 deductionsN0248 = some signsN0248 := by
  decide +kernel

def assumptionsN0249 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0249 : List SFact := assumptionsN0249 ++ signsN0195

def deductionsN0249 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0249 : List SFact := (deductionsN0249.reverse.map TopDeduction.fact) ++ initialN0249

theorem traceN0249_checked : topReplay initialN0249 deductionsN0249 = some signsN0249 := by
  decide +kernel

def assumptionsN0250 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0250 : List SFact := assumptionsN0250 ++ signsN0249

def deductionsN0250 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨3,4,7,9,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩),
   .basic (.via ⟨2,3,7,6,4,2⟩),
   .basic (.via ⟨3,4,7,9,4,2⟩),
   .basic (.via ⟨2,3,4,6,5,2⟩),
   .basic (.via ⟨2,3,4,9,5,2⟩)]

def signsN0250 : List SFact := (deductionsN0250.reverse.map TopDeduction.fact) ++ initialN0250

theorem traceN0250_checked : topReplay initialN0250 deductionsN0250 = some signsN0250 := by
  decide +kernel

def assumptionsN0251 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0251 : List SFact := assumptionsN0251 ++ signsN0249

def deductionsN0251 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨0,3,7,6,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨2,3,7,6,5,2⟩),
   .basic (.via ⟨3,4,8,9,5,2⟩)]

def signsN0251 : List SFact := (deductionsN0251.reverse.map TopDeduction.fact) ++ initialN0251

theorem traceN0251_checked : topReplay initialN0251 deductionsN0251 = some signsN0251 := by
  decide +kernel

def assumptionsN0252 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0252 : List SFact := assumptionsN0252 ++ signsN0249

def deductionsN0252 : List TopDeduction := []

def signsN0252 : List SFact := (deductionsN0252.reverse.map TopDeduction.fact) ++ initialN0252

theorem traceN0252_checked : topReplay initialN0252 deductionsN0252 = some signsN0252 := by
  decide +kernel

def assumptionsN0253 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0253 : List SFact := assumptionsN0253 ++ signsN0249

def deductionsN0253 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) false)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨0,3,7,6,4,0⟩),
   .basic (.via ⟨3,4,7,9,4,0⟩),
   .basic (.via ⟨0,3,4,6,5,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0253 : List SFact := (deductionsN0253.reverse.map TopDeduction.fact) ++ initialN0253

theorem traceN0253_checked : topReplay initialN0253 deductionsN0253 = some signsN0253 := by
  decide +kernel

def assumptionsN0254 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0254 : List SFact := assumptionsN0254 ++ signsN0249

def deductionsN0254 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,3,7,6,5,0⟩),
   .basic (.via ⟨3,4,8,9,5,0⟩)]

def signsN0254 : List SFact := (deductionsN0254.reverse.map TopDeduction.fact) ++ initialN0254

theorem traceN0254_checked : topReplay initialN0254 deductionsN0254 = some signsN0254 := by
  decide +kernel

def assumptionsN0255 : List SFact := [Bracket.fact (0,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0255 : List SFact := assumptionsN0255 ++ signsN0249

def deductionsN0255 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0255 : List SFact := (deductionsN0255.reverse.map TopDeduction.fact) ++ initialN0255

theorem traceN0255_checked : topReplay initialN0255 deductionsN0255 = some signsN0255 := by
  decide +kernel

def assumptionsN0256 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true]

def initialN0256 : List SFact := assumptionsN0256 ++ signsN0249

def deductionsN0256 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,7,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0256 : List SFact := (deductionsN0256.reverse.map TopDeduction.fact) ++ initialN0256

theorem traceN0256_checked : topReplay initialN0256 deductionsN0256 = some signsN0256 := by
  decide +kernel

def assumptionsN0257 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true]

def initialN0257 : List SFact := assumptionsN0257 ++ signsN0249

def deductionsN0257 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true))]

def signsN0257 : List SFact := (deductionsN0257.reverse.map TopDeduction.fact) ++ initialN0257

theorem traceN0257_checked : topReplay initialN0257 deductionsN0257 = some signsN0257 := by
  decide +kernel

def assumptionsN0258 : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false]

def initialN0258 : List SFact := assumptionsN0258 ++ signsN0249

def deductionsN0258 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,0,4) true)),
   .basic (.plucker ⟨7,0,3,5,8⟩ (Bracket.fact (7,0,5) true)),
   .basic (.plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,2,4) true)),
   .basic (.plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,7⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,7⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,7⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,7⟩ (Bracket.fact (8,2,5) true))]

def signsN0258 : List SFact := (deductionsN0258.reverse.map TopDeduction.fact) ++ initialN0258

theorem traceN0258_checked : topReplay initialN0258 deductionsN0258 = some signsN0258 := by
  decide +kernel

def assumptionsN0259 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def initialN0259 : List SFact := assumptionsN0259 ++ signsN0258

def deductionsN0259 : List TopDeduction :=
  [.basic (.plucker ⟨4,3,1,7,9⟩ (Bracket.fact (4,1,9) true))]

def signsN0259 : List SFact := (deductionsN0259.reverse.map TopDeduction.fact) ++ initialN0259

theorem traceN0259_checked : topReplay initialN0259 deductionsN0259 = some signsN0259 := by
  decide +kernel

def assumptionsN0260 : List SFact := [Bracket.fact (0,4,6) true]

def initialN0260 : List SFact := assumptionsN0260 ++ signsN0259

def deductionsN0260 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,9) true)),
   .basic (.plucker ⟨4,0,2,3,6⟩ (Bracket.fact (4,2,6) false)),
   .basic (.plucker ⟨4,0,2,3,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0260 : List SFact := (deductionsN0260.reverse.map TopDeduction.fact) ++ initialN0260

theorem traceN0260_checked : topReplay initialN0260 deductionsN0260 = some signsN0260 := by
  decide +kernel

def assumptionsN0261 : List SFact := [Bracket.fact (0,4,6) false]

def initialN0261 : List SFact := assumptionsN0261 ++ signsN0259

def deductionsN0261 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,5,6) false))]

def signsN0261 : List SFact := (deductionsN0261.reverse.map TopDeduction.fact) ++ initialN0261

theorem traceN0261_checked : topReplay initialN0261 deductionsN0261 = some signsN0261 := by
  decide +kernel

def assumptionsN0262 : List SFact := [Bracket.fact (2,4,6) true]

def initialN0262 : List SFact := assumptionsN0262 ++ signsN0261

def deductionsN0262 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,9) true))]

def signsN0262 : List SFact := (deductionsN0262.reverse.map TopDeduction.fact) ++ initialN0262

theorem traceN0262_checked : topReplay initialN0262 deductionsN0262 = some signsN0262 := by
  decide +kernel

def assumptionsN0263 : List SFact := [Bracket.fact (2,4,6) false]

def initialN0263 : List SFact := assumptionsN0263 ++ signsN0261

def deductionsN0263 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,5,6⟩ (Bracket.fact (2,5,6) false))]

def signsN0263 : List SFact := (deductionsN0263.reverse.map TopDeduction.fact) ++ initialN0263

theorem traceN0263_checked : topReplay initialN0263 deductionsN0263 = some signsN0263 := by
  decide +kernel

def assumptionsN0264 : List SFact := [Bracket.fact (4,1,8) true]

def initialN0264 : List SFact := assumptionsN0264 ++ signsN0263

def deductionsN0264 : List TopDeduction := []

def signsN0264 : List SFact := (deductionsN0264.reverse.map TopDeduction.fact) ++ initialN0264

theorem traceN0264_checked : topReplay initialN0264 deductionsN0264 = some signsN0264 := by
  decide +kernel

def assumptionsN0265 : List SFact := [Bracket.fact (4,1,8) false]

def initialN0265 : List SFact := assumptionsN0265 ++ signsN0263

def deductionsN0265 : List TopDeduction := []

def signsN0265 : List SFact := (deductionsN0265.reverse.map TopDeduction.fact) ++ initialN0265

theorem traceN0265_checked : topReplay initialN0265 deductionsN0265 = some signsN0265 := by
  decide +kernel

def assumptionsN0266 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) true]

def initialN0266 : List SFact := assumptionsN0266 ++ signsN0258

def deductionsN0266 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,7,9⟩ (Bracket.fact (4,2,9) false))]

def signsN0266 : List SFact := (deductionsN0266.reverse.map TopDeduction.fact) ++ initialN0266

theorem traceN0266_checked : topReplay initialN0266 deductionsN0266 = some signsN0266 := by
  decide +kernel

def assumptionsN0267 : List SFact := [Bracket.fact (0,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,9) false]

def initialN0267 : List SFact := assumptionsN0267 ++ signsN0258

def deductionsN0267 : List TopDeduction :=
  [.basic (.plucker ⟨4,0,3,7,9⟩ (Bracket.fact (4,0,9) false)),
   .basic (.plucker ⟨4,2,3,7,9⟩ (Bracket.fact (4,2,9) false)),
   .basic (.plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,0,9) false)),
   .basic (.plucker ⟨5,2,3,7,9⟩ (Bracket.fact (5,2,9) false))]

def signsN0267 : List SFact := (deductionsN0267.reverse.map TopDeduction.fact) ++ initialN0267

theorem traceN0267_checked : topReplay initialN0267 deductionsN0267 = some signsN0267 := by
  decide +kernel

def assumptionsN0268 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0268 : List SFact := assumptionsN0268 ++ signsN0195

def deductionsN0268 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) false)),
   .basic (.plucker ⟨9,0,4,5,1⟩ (Bracket.fact (9,0,5) false))]

def signsN0268 : List SFact := (deductionsN0268.reverse.map TopDeduction.fact) ++ initialN0268

theorem traceN0268_checked : topReplay initialN0268 deductionsN0268 = some signsN0268 := by
  decide +kernel

def assumptionsN0269 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0269 : List SFact := assumptionsN0269 ++ signsN0195

def deductionsN0269 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,5,1,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0269 : List SFact := (deductionsN0269.reverse.map TopDeduction.fact) ++ initialN0269

theorem traceN0269_checked : topReplay initialN0269 deductionsN0269 = some signsN0269 := by
  decide +kernel

def assumptionsN0270 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0270 : List SFact := assumptionsN0270 ++ signsN0195

def deductionsN0270 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨5,1,6,8,2,5⟩)]

def signsN0270 : List SFact := (deductionsN0270.reverse.map TopDeduction.fact) ++ initialN0270

theorem traceN0270_checked : topReplay initialN0270 deductionsN0270 = some signsN0270 := by
  decide +kernel

def assumptionsN0271 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true]

def initialN0271 : List SFact := assumptionsN0271 ++ signsN0195

def deductionsN0271 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0271 : List SFact := (deductionsN0271.reverse.map TopDeduction.fact) ++ initialN0271

theorem traceN0271_checked : topReplay initialN0271 deductionsN0271 = some signsN0271 := by
  decide +kernel

def assumptionsN0272 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0272 : List SFact := assumptionsN0272 ++ signsN0195

def deductionsN0272 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨5,1,6,8,2,4⟩)]

def signsN0272 : List SFact := (deductionsN0272.reverse.map TopDeduction.fact) ++ initialN0272

theorem traceN0272_checked : topReplay initialN0272 deductionsN0272 = some signsN0272 := by
  decide +kernel

def assumptionsN0273 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0273 : List SFact := assumptionsN0273 ++ signsN0195

def deductionsN0273 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,0,3,4,6⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,4,6⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨5,1,6,8,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,8,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,8,2,5⟩)]

def signsN0273 : List SFact := (deductionsN0273.reverse.map TopDeduction.fact) ++ initialN0273

theorem traceN0273_checked : topReplay initialN0273 deductionsN0273 = some signsN0273 := by
  decide +kernel

def assumptionsN0274 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0274 : List SFact := assumptionsN0274 ++ signsN0186

def deductionsN0274 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) false)),
   .basic (.plucker ⟨8,0,4,5,1⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨3,4,6,9,4,0⟩),
   .basic (.via ⟨0,3,4,9,5,0⟩)]

def signsN0274 : List SFact := (deductionsN0274.reverse.map TopDeduction.fact) ++ initialN0274

theorem traceN0274_checked : topReplay initialN0274 deductionsN0274 = some signsN0274 := by
  decide +kernel

def assumptionsN0275 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0275 : List SFact := assumptionsN0275 ++ signsN0186

def deductionsN0275 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,5,1,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨3,4,8,9,5,0⟩),
   .basic (.via ⟨0,6,1,7,2,4⟩)]

def signsN0275 : List SFact := (deductionsN0275.reverse.map TopDeduction.fact) ++ initialN0275

theorem traceN0275_checked : topReplay initialN0275 deductionsN0275 = some signsN0275 := by
  decide +kernel

def assumptionsN0276 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0276 : List SFact := assumptionsN0276 ++ signsN0186

def deductionsN0276 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,4⟩),
   .basic (.via ⟨0,6,1,7,2,5⟩)]

def signsN0276 : List SFact := (deductionsN0276.reverse.map TopDeduction.fact) ++ initialN0276

theorem traceN0276_checked : topReplay initialN0276 deductionsN0276 = some signsN0276 := by
  decide +kernel

def assumptionsN0277 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true]

def initialN0277 : List SFact := assumptionsN0277 ++ signsN0186

def deductionsN0277 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨4,3,1,6,8⟩ (Bracket.fact (4,1,8) true)),
   .basic (.plucker ⟨4,3,1,8,9⟩ (Bracket.fact (4,1,9) true)),
   .basic (.plucker ⟨4,3,6,7,8⟩ (Bracket.fact (4,7,8) true)),
   .basic (.plucker ⟨4,3,6,8,9⟩ (Bracket.fact (4,6,9) true)),
   .basic (.plucker ⟨4,3,7,8,9⟩ (Bracket.fact (4,7,9) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0277 : List SFact := (deductionsN0277.reverse.map TopDeduction.fact) ++ initialN0277

theorem traceN0277_checked : topReplay initialN0277 deductionsN0277 = some signsN0277 := by
  decide +kernel

def assumptionsN0278 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0278 : List SFact := assumptionsN0278 ++ signsN0186

def deductionsN0278 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩)]

def signsN0278 : List SFact := (deductionsN0278.reverse.map TopDeduction.fact) ++ initialN0278

theorem traceN0278_checked : topReplay initialN0278 deductionsN0278 = some signsN0278 := by
  decide +kernel

def assumptionsN0279 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0279 : List SFact := assumptionsN0279 ++ signsN0186

def deductionsN0279 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,0,4) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,2,4) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,4,6⟩ (Bracket.fact (8,0,4) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,4,6⟩ (Bracket.fact (8,2,4) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,4⟩),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,4,1,7,2,4⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩)]

def signsN0279 : List SFact := (deductionsN0279.reverse.map TopDeduction.fact) ++ initialN0279

theorem traceN0279_checked : topReplay initialN0279 deductionsN0279 = some signsN0279 := by
  decide +kernel

def assumptionsN0280 : List SFact := [Bracket.fact (1,8,9) false, Bracket.fact (3,8,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,8,9) true]

def initialN0280 : List SFact := assumptionsN0280 ++ signsN0000

def deductionsN0280 : List TopDeduction :=
  [.basic (.plucker ⟨8,0,3,1,9⟩ (Bracket.fact (8,0,9) true)),
   .basic (.plucker ⟨8,2,3,1,9⟩ (Bracket.fact (8,2,9) true)),
   .basic (.plucker ⟨8,3,4,1,9⟩ (Bracket.fact (8,4,1) false)),
   .basic (.plucker ⟨8,3,1,6,9⟩ (Bracket.fact (8,6,9) true)),
   .basic (.plucker ⟨8,3,1,7,9⟩ (Bracket.fact (8,7,9) true)),
   .basic (.plucker ⟨9,0,3,4,8⟩ (Bracket.fact (9,0,4) true)),
   .basic (.plucker ⟨9,0,4,1,8⟩ (Bracket.fact (9,4,1) false)),
   .basic (.plucker ⟨9,2,3,4,1⟩ (Bracket.fact (9,2,4) true)),
   .basic (.plucker ⟨9,3,4,1,6⟩ (Bracket.fact (9,4,6) false)),
   .basic (.plucker ⟨9,3,4,1,7⟩ (Bracket.fact (9,4,7) false)),
   .basic (.via ⟨4,5,1,8,0,4⟩),
   .basic (.via ⟨4,5,1,8,2,4⟩),
   .basic (.via ⟨1,0,3,6,4,8⟩),
   .basic (.via ⟨1,0,3,7,4,8⟩)]

def signsN0280 : List SFact := (deductionsN0280.reverse.map TopDeduction.fact) ++ initialN0280

theorem traceN0280_checked : topReplay initialN0280 deductionsN0280 = some signsN0280 := by
  decide +kernel

def assumptionsN0281 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0281 : List SFact := assumptionsN0281 ++ signsN0280

def deductionsN0281 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨8,0,4,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.plucker ⟨8,2,4,5,6⟩ (Bracket.fact (8,2,5) false)),
   .basic (.via ⟨4,5,6,9,5,0⟩),
   .basic (.via ⟨4,5,6,9,5,2⟩)]

def signsN0281 : List SFact := (deductionsN0281.reverse.map TopDeduction.fact) ++ initialN0281

theorem traceN0281_checked : topReplay initialN0281 deductionsN0281 = some signsN0281 := by
  decide +kernel

def assumptionsN0282 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0282 : List SFact := assumptionsN0282 ++ signsN0280

def deductionsN0282 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false))]

def signsN0282 : List SFact := (deductionsN0282.reverse.map TopDeduction.fact) ++ initialN0282

theorem traceN0282_checked : topReplay initialN0282 deductionsN0282 = some signsN0282 := by
  decide +kernel

def assumptionsN0283 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0283 : List SFact := assumptionsN0283 ++ signsN0282

def deductionsN0283 : List TopDeduction :=
  [.basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) false)),
   .basic (.plucker ⟨9,0,4,5,6⟩ (Bracket.fact (9,0,5) false)),
   .basic (.plucker ⟨9,2,4,5,6⟩ (Bracket.fact (9,2,5) false))]

def signsN0283 : List SFact := (deductionsN0283.reverse.map TopDeduction.fact) ++ initialN0283

theorem traceN0283_checked : topReplay initialN0283 deductionsN0283 = some signsN0283 := by
  decide +kernel

def assumptionsN0284 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) true, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0284 : List SFact := assumptionsN0284 ++ signsN0282

def deductionsN0284 : List TopDeduction :=
  [.basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false))]

def signsN0284 : List SFact := (deductionsN0284.reverse.map TopDeduction.fact) ++ initialN0284

theorem traceN0284_checked : topReplay initialN0284 deductionsN0284 = some signsN0284 := by
  decide +kernel

def assumptionsN0285 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0285 : List SFact := assumptionsN0285 ++ signsN0282

def deductionsN0285 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨9,0,4,5,6⟩ (Bracket.fact (9,0,5) false))]

def signsN0285 : List SFact := (deductionsN0285.reverse.map TopDeduction.fact) ++ initialN0285

theorem traceN0285_checked : topReplay initialN0285 deductionsN0285 = some signsN0285 := by
  decide +kernel

def assumptionsN0286 : List SFact := [Bracket.fact (0,6,9) true, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0286 : List SFact := assumptionsN0286 ++ signsN0282

def deductionsN0286 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,5⟩),
   .basic (.via ⟨5,1,6,8,2,5⟩)]

def signsN0286 : List SFact := (deductionsN0286.reverse.map TopDeduction.fact) ++ initialN0286

theorem traceN0286_checked : topReplay initialN0286 deductionsN0286 = some signsN0286 := by
  decide +kernel

def assumptionsN0287 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) true]

def initialN0287 : List SFact := assumptionsN0287 ++ signsN0282

def deductionsN0287 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true)),
   .basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,4,6,7,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0287 : List SFact := (deductionsN0287.reverse.map TopDeduction.fact) ++ initialN0287

theorem traceN0287_checked : topReplay initialN0287 deductionsN0287 = some signsN0287 := by
  decide +kernel

def assumptionsN0288 : List SFact := [Bracket.fact (0,6,9) false, Bracket.fact (2,6,9) false, Bracket.fact (4,6,9) false, Bracket.fact (5,6,9) false]

def initialN0288 : List SFact := assumptionsN0288 ++ signsN0282

def deductionsN0288 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,9⟩ (Bracket.fact (0,4,6) true)),
   .basic (.plucker ⟨0,2,6,7,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,6,9⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,4,6,9⟩ (Bracket.fact (5,3,9) false)),
   .basic (.plucker ⟨6,0,3,5,9⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,5,9⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨9,0,3,5,6⟩ (Bracket.fact (9,0,5) true)),
   .basic (.plucker ⟨9,2,3,5,6⟩ (Bracket.fact (9,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨5,1,6,8,0,5⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩),
   .basic (.via ⟨0,5,1,8,2,5⟩)]

def signsN0288 : List SFact := (deductionsN0288.reverse.map TopDeduction.fact) ++ initialN0288

theorem traceN0288_checked : topReplay initialN0288 deductionsN0288 = some signsN0288 := by
  decide +kernel

def assumptionsN0289 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0289 : List SFact := assumptionsN0289 ++ signsN0280

def deductionsN0289 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) false)),
   .basic (.plucker ⟨8,0,4,5,6⟩ (Bracket.fact (8,0,5) false)),
   .basic (.via ⟨4,5,6,9,5,0⟩)]

def signsN0289 : List SFact := (deductionsN0289.reverse.map TopDeduction.fact) ++ initialN0289

theorem traceN0289_checked : topReplay initialN0289 deductionsN0289 = some signsN0289 := by
  decide +kernel

def assumptionsN0290 : List SFact := [Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0290 : List SFact := assumptionsN0290 ++ signsN0280

def deductionsN0290 : List TopDeduction :=
  [.basic (.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,2,5⟩)]

def signsN0290 : List SFact := (deductionsN0290.reverse.map TopDeduction.fact) ++ initialN0290

theorem traceN0290_checked : topReplay initialN0290 deductionsN0290 = some signsN0290 := by
  decide +kernel

def assumptionsN0291 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true]

def initialN0291 : List SFact := assumptionsN0291 ++ signsN0280

def deductionsN0291 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,6) true)),
   .basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,4,6,7,8⟩ (Bracket.fact (5,7,8) true)),
   .basic (.plucker ⟨5,4,6,8,9⟩ (Bracket.fact (5,6,9) true)),
   .basic (.plucker ⟨5,4,7,8,9⟩ (Bracket.fact (5,7,9) true))]

def signsN0291 : List SFact := (deductionsN0291.reverse.map TopDeduction.fact) ++ initialN0291

theorem traceN0291_checked : topReplay initialN0291 deductionsN0291 = some signsN0291 := by
  decide +kernel

def assumptionsN0292 : List SFact := [Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) false]

def initialN0292 : List SFact := assumptionsN0292 ++ signsN0280

def deductionsN0292 : List TopDeduction :=
  [.basic (.plucker ⟨0,2,4,6,8⟩ (Bracket.fact (0,4,6) true)),
   .basic (.plucker ⟨0,2,6,7,8⟩ (Bracket.fact (0,7,8) false)),
   .basic (.plucker ⟨0,2,6,8,9⟩ (Bracket.fact (0,6,9) false)),
   .basic (.plucker ⟨0,2,7,8,9⟩ (Bracket.fact (0,7,9) false)),
   .basic (.plucker ⟨0,3,4,6,7⟩ (Bracket.fact (0,4,7) true)),
   .basic (.plucker ⟨2,0,4,6,8⟩ (Bracket.fact (2,4,6) true)),
   .basic (.plucker ⟨2,0,6,7,8⟩ (Bracket.fact (2,7,8) false)),
   .basic (.plucker ⟨2,0,6,8,9⟩ (Bracket.fact (2,6,9) false)),
   .basic (.plucker ⟨2,0,7,8,9⟩ (Bracket.fact (2,7,9) false)),
   .basic (.plucker ⟨2,3,4,6,7⟩ (Bracket.fact (2,4,7) true)),
   .basic (.plucker ⟨5,3,4,6,8⟩ (Bracket.fact (5,3,8) false)),
   .basic (.plucker ⟨6,0,3,5,8⟩ (Bracket.fact (6,0,5) true)),
   .basic (.plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,2,5) true)),
   .basic (.plucker ⟨8,0,3,5,6⟩ (Bracket.fact (8,0,5) true)),
   .basic (.plucker ⟨8,2,3,5,6⟩ (Bracket.fact (8,2,5) true)),
   .basic (.via ⟨0,6,1,7,0,5⟩),
   .basic (.via ⟨0,5,1,7,2,5⟩)]

def signsN0292 : List SFact := (deductionsN0292.reverse.map TopDeduction.fact) ++ initialN0292

theorem traceN0292_checked : topReplay initialN0292 deductionsN0292 = some signsN0292 := by
  decide +kernel

end Heilbronn.Ten.SixBoundary.ExactHull
