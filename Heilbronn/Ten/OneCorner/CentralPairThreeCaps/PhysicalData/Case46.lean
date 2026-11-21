module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalData.Common
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows8

/-! An exact physical-coordinate leaf of the three-cap proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open IntervalCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def physicalrmpmpppmm : List PhysicalFactor :=
  [⟨.endpoint (2,3,4) true 168,[((-347/500),[]),((1),[1]),((-1),[1,2]),((1),[2,3])]⟩,
   ⟨.endpoint (2,4,8) false 315,[((-159663/1000000),[]),((-1),[1]),((1),[1,11]),((-1),[3,11]),((1),[10])]⟩,
   ⟨.endpoint (2,4,9) true 42,[((-347/500),[]),((1),[1]),((-1),[1,13]),((1),[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 8,[((-93/1000),[]),((1),[1,9])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),((1),[0,12])]⟩]

def polynomialsrmpmpppmm : List Polynomial := physicalrmpmpppmm.map PhysicalFactor.polynomial

def globalsrmpmpppmm : List GlobalCut :=
  [⟨0,⟨0,true,(217283/500000)⟩⟩,
   ⟨1,⟨0,false,(164623/200000)⟩⟩,
   ⟨2,⟨1,true,(390347/1000000)⟩⟩,
   ⟨3,⟨1,false,(773233/1000000)⟩⟩,
   ⟨4,⟨2,true,(94957/250000)⟩⟩,
   ⟨5,⟨2,false,(172913/250000)⟩⟩,
   ⟨6,⟨3,true,(190197/500000)⟩⟩,
   ⟨7,⟨3,false,(169583/250000)⟩⟩,
   ⟨8,⟨4,true,(22697/100000)⟩⟩,
   ⟨9,⟨4,false,(167881/200000)⟩⟩,
   ⟨10,⟨5,true,(10687/62500)⟩⟩,
   ⟨11,⟨5,false,(844063/1000000)⟩⟩,
   ⟨12,⟨6,false,(104839/125000)⟩⟩,
   ⟨13,⟨7,true,(227397/1000000)⟩⟩,
   ⟨14,⟨7,false,(211189/250000)⟩⟩,
   ⟨15,⟨8,true,(732861/1000000)⟩⟩,
   ⟨16,⟨9,true,(119871/1000000)⟩⟩,
   ⟨17,⟨9,false,(408051/1000000)⟩⟩,
   ⟨18,⟨10,true,(170339/250000)⟩⟩,
   ⟨19,⟨11,true,(135799/200000)⟩⟩,
   ⟨20,⟨12,true,(22583/200000)⟩⟩,
   ⟨21,⟨12,false,(407361/1000000)⟩⟩,
   ⟨22,⟨13,true,(10017/12500)⟩⟩]

def cutsrmpmpppmm : List Cut :=
  [⟨3,9,true,(60137/500000)⟩,
   ⟨4,12,true,(22597/200000)⟩,
   ⟨0,1,true,(140719/200000)⟩,
   ⟨0,3,true,(56463/100000)⟩,
   ⟨1,10,true,(724293/1000000)⟩]

def midrmpmpppmm : Box := [((217283/500000),(164623/200000)),((390347/1000000),(773233/1000000)),((94957/250000),(172913/250000)),((190197/500000),(169583/250000)),((22697/100000),(167881/200000)),((10687/62500),(844063/1000000)),((31/288),(104839/125000)),((227397/1000000),(211189/250000)),((732861/1000000),(1)),((119871/1000000),(408051/1000000)),((170339/250000),(1)),((135799/200000),(1)),((22583/200000),(407361/1000000)),((10017/12500),(1))]

def boxrmpmpppmm : Box := [((217283/500000),(164623/200000)),((140719/200000),(773233/1000000)),((94957/250000),(172913/250000)),((56463/100000),(169583/250000)),((22697/100000),(167881/200000)),((10687/62500),(844063/1000000)),((31/288),(104839/125000)),((227397/1000000),(211189/250000)),((732861/1000000),(1)),((60137/500000),(408051/1000000)),((724293/1000000),(1)),((135799/200000),(1)),((22597/200000),(407361/1000000)),((10017/12500),(1))]

theorem sourcesrmpmpppmm_checked : physicalrmpmpppmm.all (fun p => p.check tablermpmpppmm stagermpmpppmm.records) = true := by
  decide +kernel

theorem cutsrmpmpppmm_checked : refineBox polynomialsrmpmpppmm midrmpmpppmm cutsrmpmpppmm = some boxrmpmpppmm := by
  decide +kernel

theorem endrmpmpppmm_checked : emptyBox polynomialsrmpmpppmm[2]! boxrmpmpppmm = true := by decide +kernel

theorem globalsrmpmpppmm_checked : applyGlobals commonBounds boundsList globalsrmpmpppmm = some midrmpmpppmm := by decide +kernel

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
