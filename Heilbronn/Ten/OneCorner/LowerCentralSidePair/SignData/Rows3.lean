module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrmmmmpmm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) false)]

def signsrmmmmpmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (271/500) .box) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) true)]

def endrmmmmpmm : Option GeometricEnd := some (.plucker ⟨4,0,5,6,7⟩ false)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmmpmm_checked :
    ((replaySigns (initial ++ pathrmmmmpmm) signsrmmmmpmm).any
      (fun tb => (endrmmmmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmpmpm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) false)]

def signsrmmmpmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (4,0,7) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,7),[],6,(Bracket.fact (2,7,6) false)⟩]

def endrmmmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmpmpm_checked :
    ((replaySigns (initial ++ pathrmmmpmpm) signsrmmmpmpm).any
      (fun tb => (endrmmmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmpmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) true)]

def signsrmmmpmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,4,5,7⟩ (Bracket.fact (6,5,7) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,7),[],6,(Bracket.fact (2,7,6) false)⟩]

def endrmmmpmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmpmpp_checked :
    ((replaySigns (initial ++ pathrmmmpmpp) signsrmmmpmpp).any
      (fun tb => (endrmmmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmmmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) false),(Bracket.fact (8,5,6) false)]

def signsrpmmmmmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [7] false (271/500) .box) ⟨(1,4,5),[],6,(Bracket.fact (4,5,6) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .outside (.capacity [7] true (127/200) .box) ⟨(1,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmmmmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmmmmm_checked :
    ((replaySigns (initial ++ pathrpmmmmmm) signsrpmmmmmm).any
      (fun tb => (endrpmmmmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmmmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) false),(Bracket.fact (8,5,6) true)]

def signsrpmmmmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [7] false (271/500) .box) ⟨(1,4,5),[],6,(Bracket.fact (4,5,6) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,1,5,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmmmmp : Option GeometricEnd := some (.cluster 0 1 8 6 5 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmmmmp_checked :
    ((replaySigns (initial ++ pathrpmmmmmp) signsrpmmmmmp).any
      (fun tb => (endrpmmmmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmmmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false)]

def signsrpmmmmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmmmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmmmpm_checked :
    ((replaySigns (initial ++ pathrpmmmmpm) signsrpmmmmpm).any
      (fun tb => (endrpmmmmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmmmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) true)]

def signsrpmmmmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,1,5,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,6,9⟩ (Bracket.fact (7,1,9) false),
   .plucker ⟨7,1,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,1,3,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmmmpp : Option GeometricEnd := some (.cluster 0 1 8 6 5 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmmmpp_checked :
    ((replaySigns (initial ++ pathrpmmmmpp) signsrpmmmmpp).any
      (fun tb => (endrpmmmmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) true)]

def signsrpmmpppp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,7,6,(.quad (1,2,3,4)),3,false⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false)]

def endrpmmpppp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppp_checked :
    ((replaySigns (initial ++ pathrpmmpppp) signsrpmmpppp).any
      (fun tb => (endrpmmpppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) false),(Bracket.fact (3,5,6) false)]

def signsrppmmmmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,5,7) false)]

def endrppmmmmm : Option GeometricEnd := some (.cluster 1 3 0 5 6 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmmm_checked :
    ((replaySigns (initial ++ pathrppmmmmm) signsrppmmmmm).any
      (fun tb => (endrppmmmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) false),(Bracket.fact (3,5,6) true)]

def signsrppmmmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true)]

def endrppmmmmp : Option GeometricEnd := some (.cluster 0 1 3 6 5 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmmp_checked :
    ((replaySigns (initial ++ pathrppmmmmp) signsrppmmmmp).any
      (fun tb => (endrppmmmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) true)]

def signsrppmmmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,7),[],0,(Bracket.fact (7,3,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨0,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,2,3,4⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,0,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,3,4⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false)]

def endrppmmmpp : Option GeometricEnd := some (.cap (0,1,4) [6,7] false (127/200) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmpp_checked :
    ((replaySigns (initial ++ pathrppmmmpp) signsrppmmmpp).any
      (fun tb => (endrppmmmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) false)]

def signsrppmmpmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,2,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,4,9) false)]

def endrppmmpmm : Option GeometricEnd := some (.cap (1,2,4) [6,7] true (127/200) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmm_checked :
    ((replaySigns (initial ++ pathrppmmpmm) signsrppmmpmm).any
      (fun tb => (endrppmmpmm).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
