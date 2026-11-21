module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrppmmpmpppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (1,7,8) true)]

def signsrppmmpmpppp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 2 8 true) ⟨(1,4,7),[],8,(Bracket.fact (4,7,8) true)⟩,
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.four [5,6,7]) ⟨(0,1,8),[],9,(Bracket.fact (1,8,9) true)⟩,
   .outside (.capacity [6] true (40801583/63500000) .box) ⟨(0,3,5),[],7,(Bracket.fact (3,5,7) false)⟩,
   .outside (.capacity [6] false (2010130013/3175000000) .box) ⟨(0,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .mesh (0,1,3,7,5,6) true,
   .mesh (0,1,8,7,5,6) true,
   .mesh (0,1,9,7,5,6) true]

def endrppmmpmpppp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmpppp_checked :
    ((replaySigns (initial ++ pathrppmmpmpppp) signsrppmmpmpppp).any
      (fun tb => (endrppmmpmpppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) false)]

def signsrppmmppmpmm : List SignStep :=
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
   .outside (.capacity [7] false (271/500) .box) ⟨(1,4,5),[],6,(Bracket.fact (4,5,6) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .outside (.capacity [7] true (127/200) .box) ⟨(1,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .plucker ⟨4,0,1,2,6⟩ (Bracket.fact (4,0,6) true)]

def endrppmmppmpmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpmm_checked :
    ((replaySigns (initial ++ pathrppmmppmpmm) signsrppmmppmpmm).any
      (fun tb => (endrppmmppmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppppmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true)]

def signsrppmmppppmp : List SignStep :=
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
   .line ⟨6,7,6,(.quad (1,2,3,4)),3,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrppmmppppmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppppmp_checked :
    ((replaySigns (initial ++ pathrppmmppppmp) signsrppmmppppmp).any
      (fun tb => (endrppmmppppmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmppmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false),(Bracket.fact (1,7,8) true)]

def signsrpmmpmpmppmp : List SignStep :=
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.four [5,6,7]) ⟨(0,1,8),[],9,(Bracket.fact (1,8,9) true)⟩,
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,7,9) true),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) false),
   .mesh (0,1,8,7,5,6) true,
   .mesh (0,1,9,7,5,6) true]

def endrpmmpmpmppmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmppmp_checked :
    ((replaySigns (initial ++ pathrpmmpmpmppmp) signsrpmmpmpmppmp).any
      (fun tb => (endrpmmpmpmppmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmmpmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true),(Bracket.fact (1,6,8) false)]

def signsrpmmppmmpmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 2 8 true) ⟨(0,1,6),[],8,(Bracket.fact (6,0,8) true)⟩,
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 4 1 true) ⟨(5,6,8),[],1,(Bracket.fact (5,6,1) true)⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .outside (.capacity [6,7] false (19683941/25400000) .box) ⟨(1,3,8),[],9,(Bracket.fact (8,1,9) true)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨1,0,6,8,9⟩ (Bracket.fact (1,6,9) false),
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,4,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmppmmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmpmpm_checked :
    ((replaySigns (initial ++ pathrpmmppmmpmpm) signsrpmmppmmpmpm).any
      (fun tb => (endrpmmppmmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmmpmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true),(Bracket.fact (1,6,8) true)]

def signsrpmmppmmpmpp : List SignStep :=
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
   .outside (.support 2 8 true) ⟨(1,4,6),[],8,(Bracket.fact (4,6,8) true)⟩,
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true),
   .outside (.four [5,6,9]) ⟨(0,1,8),[],7,(Bracket.fact (1,8,7) true)⟩]

def endrpmmppmmpmpp : Option GeometricEnd := some (.cluster 0 8 4 7 6 9)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmpmpp_checked :
    ((replaySigns (initial ++ pathrpmmppmmpmpp) signsrpmmppmmpmpp).any
      (fun tb => (endrpmmppmmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmmpppm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (0,6,9) false)]

def signsrpmmppmmpppm : List SignStep :=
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
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [7] false (39077/62500) .box) ⟨(1,4,6),[],8,(Bracket.fact (4,6,8) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,4,6,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmppmmpppm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmpppm_checked :
    ((replaySigns (initial ++ pathrpmmppmmpppm) signsrpmmppmmpppm).any
      (fun tb => (endrpmmppmmpppm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppmpmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) false),(Bracket.fact (0,5,7) false),(Bracket.fact (0,6,9) false)]

def signsrpmmpppmpmmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,5,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,6,7),[],3,(Bracket.fact (6,7,3) false)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .line ⟨0,6,9,(.triangle (0,3,8)),8,false⟩,
   .line ⟨0,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmpppmpmmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppmpmmm_checked :
    ((replaySigns (initial ++ pathrpmmpppmpmmm) signsrpmmpppmpmmm).any
      (fun tb => (endrpmmpppmpmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppmpmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) false),(Bracket.fact (0,5,7) false),(Bracket.fact (0,6,9) true)]

def signsrpmmpppmpmmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,5,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,6,7),[],3,(Bracket.fact (6,7,3) false)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .line ⟨0,7,9,(.triangle (2,3,8)),9,false⟩,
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
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .outside (.capacity [9] true (87606223/127000000) .box) ⟨(3,6,8),[],5,(Bracket.fact (3,6,5) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,2,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false)]

def endrpmmpppmpmmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppmpmmp_checked :
    ((replaySigns (initial ++ pathrpmmpppmpmmp) signsrpmmpppmpmmp).any
      (fun tb => (endrpmmpppmpmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmpppmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true),(Bracket.fact (1,7,8) false),(Bracket.fact (1,7,9) true)]

def signsrppmmpmpppmp : List SignStep :=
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,6,7,9⟩ (Bracket.fact (1,6,9) true),
   .plucker ⟨1,0,7,8,9⟩ (Bracket.fact (1,8,9) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨8,0,1,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.capacity [6] true (40801583/63500000) .box) ⟨(0,3,5),[],7,(Bracket.fact (3,5,7) false)⟩,
   .outside (.capacity [6] false (2010130013/3175000000) .box) ⟨(0,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .mesh (0,1,3,7,5,6) true,
   .mesh (0,1,9,7,5,6) true]

def endrppmmpmpppmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmpppmp_checked :
    ((replaySigns (initial ++ pathrppmmpmpppmp) signsrppmmpmpppmp).any
      (fun tb => (endrppmmpmpppmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) true),(Bracket.fact (8,5,6) true)]

def signsrppmmppmpmpp : List SignStep :=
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
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [7] false (39077/62500) .box) ⟨(1,4,6),[],8,(Bracket.fact (4,6,8) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrppmmppmpmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpmpp_checked :
    ((replaySigns (initial ++ pathrppmmppmpmpp) signsrppmmppmpmpp).any
      (fun tb => (endrppmmppmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppppmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) false)]

def signsrppmmppppmmm : List SignStep :=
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
   .line ⟨6,7,6,(.quad (1,2,3,4)),3,false⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrppmmppppmmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppppmmm_checked :
    ((replaySigns (initial ++ pathrppmmppppmmm) signsrppmmppppmmm).any
      (fun tb => (endrppmmppppmmm).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
