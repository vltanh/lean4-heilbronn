module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrppmmppppmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true)]

def signsrppmmppppmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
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
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,7,6,(.quad (1,2,3,4)),3,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true),
   .mesh (0,1,3,7,5,6) true]

def endrppmmppppmmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppppmmp_checked :
    ((replaySigns (initial ++ pathrppmmppppmmp) signsrppmmppppmmp).any
      (fun tb => (endrppmmppppmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmppmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) true)]

def signsrpmmpmpmppmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨0,6,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,6,7,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,9,7,5,6) true]

def endrpmmpmpmppmmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmppmmp_checked :
    ((replaySigns (initial ++ pathrpmmpmpmppmmp) signsrpmmpmpmppmmp).any
      (fun tb => (endrpmmpmpmppmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmmppppm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) true),(Bracket.fact (1,7,8) false)]

def signsrpmmppmmppppm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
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
   .line ⟨6,9,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [6] true (2849236491/7210000000) .box) ⟨(0,2,9),[],7,(Bracket.fact (9,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.capacity [9] true (87606223/127000000) .box) ⟨(3,6,8),[],5,(Bracket.fact (3,6,5) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,4,6,9⟩ (Bracket.fact (7,4,9) false)]

def endrpmmppmmppppm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmppppm_checked :
    ((replaySigns (initial ++ pathrpmmppmmppppm) signsrpmmppmmppppm).any
      (fun tb => (endrpmmppmmppppm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmmppppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) true),(Bracket.fact (1,7,8) true)]

def signsrpmmppmmppppp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 2 8 true) ⟨(1,4,7),[],8,(Bracket.fact (4,7,8) true)⟩,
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
   .line ⟨6,9,9,(.triangle (0,3,8)),8,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (2849236491/7210000000) .box) ⟨(0,2,9),[],7,(Bracket.fact (9,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.capacity [9] true (87606223/127000000) .box) ⟨(3,6,8),[],5,(Bracket.fact (3,6,5) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,4,6,9⟩ (Bracket.fact (7,4,9) false),
   .outside (.four [5,6,7]) ⟨(0,1,8),[],9,(Bracket.fact (1,8,9) true)⟩,
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .mesh (0,1,8,7,5,6) true]

def endrpmmppmmppppp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmppppp_checked :
    ((replaySigns (initial ++ pathrpmmppmmppppp) signsrpmmppmmppppp).any
      (fun tb => (endrpmmppmmppppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmpppmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) false),(Bracket.fact (1,8,9) false)]

def signsrppmmpmpppmmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 2 8 true) ⟨(1,4,9),[],8,(Bracket.fact (4,9,8) true)⟩,
   .outside (.support 2 8 true) ⟨(1,7,9),[],8,(Bracket.fact (7,9,8) true)⟩,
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
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,9,(.triangle (0,3,8)),0,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrppmmpmpppmmm : Option GeometricEnd := some (.cluster 0 1 8 9 5 6)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmpppmmm_checked :
    ((replaySigns (initial ++ pathrppmmpmpppmmm) signsrppmmpmpppmmm).any
      (fun tb => (endrppmmpmpppmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmpppmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) false),(Bracket.fact (1,8,9) true)]

def signsrppmmpmpppmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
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
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨8,9,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [9] true (87606223/127000000) .box) ⟨(3,5,8),[],7,(Bracket.fact (3,5,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,6,8,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .mesh (0,1,3,7,5,6) true]

def endrppmmpmpppmmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmpppmmp_checked :
    ((replaySigns (initial ++ pathrppmmpmpppmmp) signsrppmmpmpppmmp).any
      (fun tb => (endrppmmpmpppmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpmpmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) false)]

def signsrppmmppmpmpmm : List SignStep :=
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
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩]

def endrppmmppmpmpmm : Option GeometricEnd := some (.cluster 0 4 3 6 5 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpmpmm_checked :
    ((replaySigns (initial ++ pathrppmmppmpmpmm) signsrppmmppmpmpmm).any
      (fun tb => (endrppmmppmpmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmppmmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) false),(Bracket.fact (1,8,9) false)]

def signsrpmmpmpmppmmmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 2 8 true) ⟨(1,4,9),[],8,(Bracket.fact (4,9,8) true)⟩,
   .outside (.support 2 8 true) ⟨(1,7,9),[],8,(Bracket.fact (7,9,8) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨0,6,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,9,(.triangle (0,3,8)),0,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmpmpmppmmmm : Option GeometricEnd := some (.cluster 0 1 8 9 5 6)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmppmmmm_checked :
    ((replaySigns (initial ++ pathrpmmpmpmppmmmm) signsrpmmpmpmppmmmm).any
      (fun tb => (endrpmmpmpmppmmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpmpmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true),(Bracket.fact (1,6,8) false)]

def signsrppmmppmpmpmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 2 8 true) ⟨(0,1,6),[],8,(Bracket.fact (6,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 4 1 true) ⟨(5,6,8),[],1,(Bracket.fact (5,6,1) true)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .outside (.support 4 1 true) ⟨(6,8,9),[],1,(Bracket.fact (9,6,1) true)⟩,
   .outside (.support 4 1 true) ⟨(7,8,9),[],1,(Bracket.fact (9,7,1) true)⟩,
   .mesh (0,1,3,7,5,6) true]

def endrppmmppmpmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpmpmpm_checked :
    ((replaySigns (initial ++ pathrppmmppmpmpmpm) signsrppmmppmpmpmpm).any
      (fun tb => (endrppmmppmpmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpmpmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true),(Bracket.fact (1,6,8) true)]

def signsrppmmppmpmpmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 2 8 true) ⟨(1,4,6),[],8,(Bracket.fact (4,6,8) true)⟩,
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
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true),
   .outside (.four [5,6,9]) ⟨(0,1,8),[],7,(Bracket.fact (1,8,7) true)⟩]

def endrppmmppmpmpmpp : Option GeometricEnd := some (.cluster 0 8 4 7 6 9)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpmpmpp_checked :
    ((replaySigns (initial ++ pathrppmmppmpmpmpp) signsrppmmppmpmpmpp).any
      (fun tb => (endrppmmppmpmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmppmmmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) false),(Bracket.fact (1,8,9) true),(Bracket.fact (2,4,6) false)]

def signsrpmmpmpmppmmmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 3 4 true) ⟨(0,2,6),[],4,(Bracket.fact (6,0,4) false)⟩,
   .outside (.support 3 4 true) ⟨(0,6,7),[],4,(Bracket.fact (7,0,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨0,6,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨8,9,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,6,8,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,4,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmpmpmppmmmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmppmmmpm_checked :
    ((replaySigns (initial ++ pathrpmmpmpmppmmmpm) signsrpmmpmpmppmmmpm).any
      (fun tb => (endrpmmpmpmppmmmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmppmmmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) false),(Bracket.fact (1,8,9) true),(Bracket.fact (2,4,6) true)]

def signsrpmmpmpmppmmmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 2 8 true) ⟨(0,1,7),[],8,(Bracket.fact (7,0,8) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 3 4 true) ⟨(2,6,8),[],4,(Bracket.fact (6,8,4) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .line ⟨0,6,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨4,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨8,9,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [6] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,6,8,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmpmpmppmmmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmppmmmpp_checked :
    ((replaySigns (initial ++ pathrpmmpmpmppmmmpp) signsrpmmpmpmppmmmpp).any
      (fun tb => (endrpmmpmpmppmmmpp).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
