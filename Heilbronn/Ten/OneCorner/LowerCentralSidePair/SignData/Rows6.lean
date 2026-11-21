module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrpmmppmmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) false),(Bracket.fact (4,5,7) false),(Bracket.fact (8,5,6) false)]

def signsrpmmppmmmm : List SignStep :=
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
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .outside (.capacity [7] true (127/200) .box) ⟨(1,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmppmmmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmmmm_checked :
    ((replaySigns (initial ++ pathrpmmppmmmm) signsrpmmppmmmm).any
      (fun tb => (endrpmmppmmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) false)]

def signsrpmmpppmmm : List SignStep :=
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
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmpppmmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppmmm_checked :
    ((replaySigns (initial ++ pathrpmmpppmmm) signsrpmmpppmmm).any
      (fun tb => (endrpmmpppmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true)]

def signsrpmmpppmmp : List SignStep :=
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmpppmmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppmmp_checked :
    ((replaySigns (initial ++ pathrpmmpppmmp) signsrpmmpppmmp).any
      (fun tb => (endrpmmpppmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpppmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) true)]

def signsrpmmpppmpp : List SignStep :=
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
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false)]

def endrpmmpppmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpppmpp_checked :
    ((replaySigns (initial ++ pathrpmmpppmpp) signsrpmmpppmpp).any
      (fun tb => (endrpmmpppmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmpmmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) false),(Bracket.fact (3,5,7) false)]

def signsrppmmmpmmm : List SignStep :=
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
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩]

def endrppmmmpmmm : Option GeometricEnd := some (.cluster 1 3 0 5 6 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmpmmm_checked :
    ((replaySigns (initial ++ pathrppmmmpmmm) signsrppmmmpmmm).any
      (fun tb => (endrppmmmpmmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmpmmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) false),(Bracket.fact (3,5,7) true)]

def signsrppmmmpmmp : List SignStep :=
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
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,1,4,5,7⟩ (Bracket.fact (6,4,5) true)]

def endrppmmmpmmp : Option GeometricEnd := some (.cluster 0 1 3 6 5 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmpmmp_checked :
    ((replaySigns (initial ++ pathrppmmmpmmp) signsrppmmmpmmp).any
      (fun tb => (endrppmmmpmmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmpmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) false)]

def signsrppmmpmpmm : List SignStep :=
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
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,5,6,7⟩ (Bracket.fact (8,5,7) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .mesh (0,1,3,7,5,6) true,
   .mesh (0,3,4,7,6,5) false,
   .line ⟨5,7,9,(.triangle (2,3,8)),9,false⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrppmmpmpmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmpmm_checked :
    ((replaySigns (initial ++ pathrppmmpmpmm) signsrppmmpmpmm).any
      (fun tb => (endrppmmpmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmpmppm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (8,5,6) true),(Bracket.fact (0,4,5) false)]

def signsrppmmpmppm : List SignStep :=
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
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,4,5,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .outside (.capacity [6] true (40801583/63500000) .box) ⟨(0,3,5),[],7,(Bracket.fact (3,5,7) false)⟩,
   .outside (.capacity [6] false (2010130013/3175000000) .box) ⟨(0,5,9),[],7,(Bracket.fact (5,9,7) true)⟩,
   .mesh (0,1,3,7,5,6) true,
   .mesh (0,3,4,7,6,5) false]

def endrppmmpmppm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmpmppm_checked :
    ((replaySigns (initial ++ pathrppmmpmppm) signsrppmmpmppm).any
      (fun tb => (endrppmmpmppm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) true)]

def signsrppmmppmpp : List SignStep :=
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
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true)]

def endrppmmppmpp : Option GeometricEnd := some (.cluster 0 3 1 5 6 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppmpp_checked :
    ((replaySigns (initial ++ pathrppmmppmpp) signsrppmmppmpp).any
      (fun tb => (endrppmmppmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmppppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (3,5,7) true)]

def signsrppmmppppp : List SignStep :=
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
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false)]

def endrppmmppppp : Option GeometricEnd := some (.cluster 0 3 1 5 6 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmppppp_checked :
    ((replaySigns (initial ++ pathrppmmppppp) signsrppmmppppp).any
      (fun tb => (endrppmmppppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmpmppmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) false)]

def signsrppmpmppmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨0,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .mesh (0,3,4,7,6,5) false]

def endrppmpmppmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmpmppmm_checked :
    ((replaySigns (initial ++ pathrppmpmppmm) signsrppmpmppmm).any
      (fun tb => (endrppmpmppmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmpmppmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true),(Bracket.fact (8,5,6) false),(Bracket.fact (0,4,5) true)]

def signsrppmpmppmp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 3 4 true) ⟨(0,2,5),[],4,(Bracket.fact (2,5,4) false)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨0,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],6,(Bracket.fact (4,0,6) true)⟩,
   .outside (.capacity [5] false (127/200) .box) ⟨(0,1,4),[],7,(Bracket.fact (4,0,7) true)⟩,
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,1,7,9⟩ (Bracket.fact (8,7,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true)]

def endrppmpmppmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmpmppmp_checked :
    ((replaySigns (initial ++ pathrppmpmppmp) signsrppmpmppmp).any
      (fun tb => (endrppmpmppmp).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
