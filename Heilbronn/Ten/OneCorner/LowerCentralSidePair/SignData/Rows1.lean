module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) true)]

def signsrmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,3,4⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,0,2,4,5⟩ (Bracket.fact (6,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,3,4⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,0,2,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false)]

def endrmpp : Option GeometricEnd := some (.cap (0,1,4) [6,7] false (127/200) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmpp_checked :
    ((replaySigns (initial ++ pathrmpp) signsrmpp).any
      (fun tb => (endrmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (4,6,7) true)]

def signsrmmpp : List SignStep :=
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
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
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
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,7),[],6,(Bracket.fact (2,7,6) false)⟩,
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false)]

def endrmmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmpp_checked :
    ((replaySigns (initial ++ pathrmmpp) signsrmmpp).any
      (fun tb => (endrmmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmpmm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) false)]

def signsrmpmm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .outside (.capacity [6] false (271/500) .box) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) true)]

def endrmpmm : Option GeometricEnd := some (.plucker ⟨4,0,5,6,7⟩ false)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmpmm_checked :
    ((replaySigns (initial ++ pathrmpmm) signsrmpmm).any
      (fun tb => (endrmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) false)]

def signsrpmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,1,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,6,7),[],3,(Bracket.fact (6,7,3) false)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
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
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) false)]

def endrpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmpm_checked :
    ((replaySigns (initial ++ pathrpmpm) signsrpmpm).any
      (fun tb => (endrpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) true)]

def signsrpppp : List SignStep :=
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
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,0,2,3,4⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) true),
   .plucker ⟨7,0,2,3,4⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,0,3,4,9⟩ (Bracket.fact (7,4,9) false)]

def endrpppp : Option GeometricEnd := some (.cap (0,1,4) [6,7] false (127/200) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpppp_checked :
    ((replaySigns (initial ++ pathrpppp) signsrpppp).any
      (fun tb => (endrpppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (4,6,7) true)]

def signsrmmmpp : List SignStep :=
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
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,7),[],6,(Bracket.fact (2,7,6) false)⟩,
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,0,2,5,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false)]

def endrmmmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmpp_checked :
    ((replaySigns (initial ++ pathrmmmpp) signsrmmmpp).any
      (fun tb => (endrmmmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmpmm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) false)]

def signsrmmpmm : List SignStep :=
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
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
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
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [6] false (271/500) .box) ⟨(1,4,5),[],7,(Bracket.fact (4,5,7) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,6,9⟩ (Bracket.fact (0,6,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,2,5,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,0,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,2,7,9⟩ (Bracket.fact (4,7,9) true)]

def endrmmpmm : Option GeometricEnd := some (.plucker ⟨4,0,5,6,7⟩ false)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmpmm_checked :
    ((replaySigns (initial ++ pathrmmpmm) signsrmmpmm).any
      (fun tb => (endrmmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmpmpm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) false)]

def signsrmpmpm : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (4,0,7) false)⟩]

def endrmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmpmpm_checked :
    ((replaySigns (initial ++ pathrmpmpm) signsrmpmpm).any
      (fun tb => (endrmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmpmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) true)]

def signsrmpmpp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (6,0,3) true)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,5),[],0,(Bracket.fact (4,5,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,6,8),[],0,(Bracket.fact (6,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩]

def endrmpmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmpmpp_checked :
    ((replaySigns (initial ++ pathrmpmpp) signsrmpmpp).any
      (fun tb => (endrmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true)]

def signsrpmppp : List SignStep :=
  [.box (0,4,9) false (-1203792909/7210000000),
   .box (1,2,9) true (-222759/5000000),
   .box (1,3,5) false (831/63500),
   .box (1,3,9) false (-2583767/36050000),
   .box (2,3,5) true (617153/12700000),
   .box (2,4,9) false (3643/50000),
   .box (2,5,9) false (29451633927/457835000000),
   .box (4,5,8) true (1327/15875),
   .outside (.support 8 3 true) ⟨(0,1,6),[],3,(Bracket.fact (1,6,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,1,7),[],3,(Bracket.fact (7,0,3) true)⟩,
   .outside (.support 8 3 true) ⟨(0,6,7),[],3,(Bracket.fact (6,7,3) false)⟩,
   .outside (.support 0 2 true) ⟨(1,4,5),[],2,(Bracket.fact (4,5,2) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,8),[],1,(Bracket.fact (5,8,1) true)⟩,
   .outside (.support 8 3 true) ⟨(2,5,9),[],3,(Bracket.fact (5,9,3) true)⟩,
   .outside (.support 3 4 true) ⟨(2,5,9),[],4,(Bracket.fact (5,9,4) true)⟩,
   .outside (.support 4 1 true) ⟨(2,5,9),[],1,(Bracket.fact (5,9,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,4,6),[],0,(Bracket.fact (4,6,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,8),[],0,(Bracket.fact (5,8,0) false)⟩,
   .outside (.support 0 2 true) ⟨(3,5,9),[],0,(Bracket.fact (5,9,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,6,7),[],1,(Bracket.fact (6,7,1) true)⟩,
   .outside (.support 0 2 true) ⟨(3,7,8),[],0,(Bracket.fact (7,8,0) false)⟩,
   .outside (.support 4 1 true) ⟨(3,7,8),[],1,(Bracket.fact (7,8,1) false)⟩,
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
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true)]

def endrpmppp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmppp_checked :
    ((replaySigns (initial ++ pathrpmppp) signsrpmppp).any
      (fun tb => (endrpmppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpppmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) true)]

def signsrpppmp : List SignStep :=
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
   .outside (.support 4 1 true) ⟨(3,6,8),[],1,(Bracket.fact (6,8,1) false)⟩,
   .line ⟨0,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨1,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨2,6,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨2,7,9,(.triangle (2,3,8)),9,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨3,6,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨3,7,9,(.triangle (2,3,8)),9,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,false⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] true (153/500) .box) ⟨(1,3,4),[],7,(Bracket.fact (1,3,7) false)⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,0,5) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,1,4,5,7⟩ (Bracket.fact (6,4,5) true)]

def endrpppmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpppmp_checked :
    ((replaySigns (initial ++ pathrpppmp) signsrpppmp).any
      (fun tb => (endrpppmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmmmm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) false),(Bracket.fact (4,5,6) false)]

def signsrmmmmmm : List SignStep :=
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
   .plucker ⟨4,1,2,5,6⟩ (Bracket.fact (4,2,6) false),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨4,1,2,6,9⟩ (Bracket.fact (4,6,9) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) true)]

def endrmmmmmm : Option GeometricEnd := some (.plucker ⟨6,0,1,5,7⟩ false)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmmmm_checked :
    ((replaySigns (initial ++ pathrmmmmmm) signsrmmmmmm).any
      (fun tb => (endrmmmmmm).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
