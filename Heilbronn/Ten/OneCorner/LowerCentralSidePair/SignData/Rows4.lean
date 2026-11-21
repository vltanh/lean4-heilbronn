module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Literal orientation certificates from the one-lower, two-central, right-pair proof. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace

def pathrppmpmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) false)]

def signsrppmpmpm : List SignStep :=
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
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,3,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,3,4,5⟩ (Bracket.fact (7,4,5) true)]

def endrppmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmpmpm_checked :
    ((replaySigns (initial ++ pathrppmpmpm) signsrppmpmpm).any
      (fun tb => (endrppmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmpppm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) false)]

def signsrppmpppm : List SignStep :=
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
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨6,1,2,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true)]

def endrppmpppm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmpppm_checked :
    ((replaySigns (initial ++ pathrppmpppm) signsrppmpppm).any
      (fun tb => (endrppmpppm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmpppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,6) true)]

def signsrppmpppp : List SignStep :=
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
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true)]

def endrppmpppp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmpppp_checked :
    ((replaySigns (initial ++ pathrppmpppp) signsrppmpppp).any
      (fun tb => (endrppmpppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmmmpmp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) false),(Bracket.fact (0,5,9) true)]

def signsrmmmmmpmp : List SignStep :=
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
   .line ⟨5,9,9,(.triangle (0,3,8)),8,false⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],6,(Bracket.fact (3,0,6) false)⟩,
   .outside (.capacity [5] true (115189/200000) .box) ⟨(0,2,3),[],7,(Bracket.fact (3,0,7) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],5,(Bracket.fact (8,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [5] true (2849236491/7210000000) .box) ⟨(0,2,9),[],6,(Bracket.fact (9,0,6) false)⟩,
   .outside (.capacity [5] true (2849236491/7210000000) .box) ⟨(0,2,9),[],7,(Bracket.fact (9,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,2,7,9⟩ (Bracket.fact (4,7,9) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (4,0,7) false)⟩]

def endrmmmmmpmp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmmmpmp_checked :
    ((replaySigns (initial ++ pathrmmmmmpmp) signsrmmmmmpmp).any
      (fun tb => (endrmmmmmpmp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmmpmpm : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) false)]

def signsrmmmmpmpm : List SignStep :=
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
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (4,0,7) false)⟩]

def endrmmmmpmpm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmmpmpm_checked :
    ((replaySigns (initial ++ pathrmmmmpmpm) signsrmmmmpmpm).any
      (fun tb => (endrmmmmpmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrmmmmpmpp : List SFact := [(Bracket.fact (0,3,5) false),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (4,5,6) true),(Bracket.fact (4,5,7) true)]

def signsrmmmmpmpp : List SignStep :=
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
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true),
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],6,(Bracket.fact (2,4,6) false)⟩,
   .outside (.capacity [5] true (127/200) .box) ⟨(0,2,4),[],7,(Bracket.fact (2,4,7) false)⟩]

def endrmmmmpmpp : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrmmmmpmpp_checked :
    ((replaySigns (initial ++ pathrmmmmpmpp) signsrmmmmpmpp).any
      (fun tb => (endrmmmmpmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmpmm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) false),(Bracket.fact (8,5,6) false)]

def signsrpmmpmpmm : List SignStep :=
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
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,7,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
   .outside (.capacity [6] true (87606223/127000000) .box) ⟨(3,5,8),[],9,(Bracket.fact (5,8,9) false)⟩,
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) false),
   .plucker ⟨6,0,2,5,9⟩ (Bracket.fact (6,0,9) true),
   .plucker ⟨8,0,1,5,9⟩ (Bracket.fact (8,1,9) true),
   .plucker ⟨8,0,4,5,9⟩ (Bracket.fact (8,4,9) true),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) true),
   .plucker ⟨8,0,5,7,9⟩ (Bracket.fact (8,7,9) true)]

def endrpmmpmpmm : Option GeometricEnd := none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmpmm_checked :
    ((replaySigns (initial ++ pathrpmmpmpmm) signsrpmmpmpmm).any
      (fun tb => (endrpmmpmpmm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmppm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) true),(Bracket.fact (8,5,6) false)]

def signsrpmmpmppm : List SignStep :=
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
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,2,3,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,5,6,7⟩ (Bracket.fact (8,5,7) false)]

def endrpmmpmppm : Option GeometricEnd := some (.cap (3,5,8) [6,7] true (87606223/127000000) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmppm_checked :
    ((replaySigns (initial ++ pathrpmmpmppm) signsrpmmpmppm).any
      (fun tb => (endrpmmpmppm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmpmppp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) false),(Bracket.fact (4,6,7) true),(Bracket.fact (3,5,7) true),(Bracket.fact (8,5,6) true)]

def signsrpmmpmppp : List SignStep :=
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
   .outside (.capacity [6] true (115189/200000) .box) ⟨(0,2,7),[],5,(Bracket.fact (7,0,5) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],6,(Bracket.fact (8,0,6) false)⟩,
   .outside (.capacity [] true (93/500) .sidePair) ⟨(0,2,8),[],7,(Bracket.fact (8,0,7) false)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨6,1,3,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.capacity [6] false (1302044845163/2289175000000) .box) ⟨(2,5,9),[],7,(Bracket.fact (5,9,7) true)⟩]

def endrpmmpmppp : Option GeometricEnd := some (.cap (3,5,8) [7,9] true (87606223/127000000) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmpmppp_checked :
    ((replaySigns (initial ++ pathrpmmpmppp) signsrpmmpmppp).any
      (fun tb => (endrpmmpmppp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmpm : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) true),(Bracket.fact (8,5,6) false)]

def signsrpmmppmpm : List SignStep :=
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
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false)]

def endrpmmppmpm : Option GeometricEnd := some (.cap (3,5,8) [6,7] true (87606223/127000000) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmpm_checked :
    ((replaySigns (initial ++ pathrpmmppmpm) signsrpmmppmpm).any
      (fun tb => (endrpmmppmpm).all (fun g => g.check tb))) = true := by decide +kernel

def pathrpmmppmpp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) true),(Bracket.fact (2,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,7) true),(Bracket.fact (8,5,6) true)]

def signsrpmmppmpp : List SignStep :=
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
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],7,(Bracket.fact (5,8,7) true)⟩,
   .outside (.capacity [6] false (27769359917/45783500000) .box) ⟨(2,5,8),[],9,(Bracket.fact (5,8,9) true)⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,3,7,9⟩ (Bracket.fact (0,7,9) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,6,8,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,4,5,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,1,2,5,9⟩ (Bracket.fact (6,1,9) false),
   .plucker ⟨6,1,2,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,4,9⟩ (Bracket.fact (6,4,9) false),
   .plucker ⟨7,3,4,6,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,3,4,6,9⟩ (Bracket.fact (7,4,9) false),
   .plucker ⟨8,0,5,6,9⟩ (Bracket.fact (8,6,9) false),
   .outside (.capacity [6] false (1302044845163/2289175000000) .box) ⟨(2,5,9),[],7,(Bracket.fact (5,9,7) true)⟩]

def endrpmmppmpp : Option GeometricEnd := some (.cap (3,5,8) [7,9] true (87606223/127000000) .box)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrpmmppmpp_checked :
    ((replaySigns (initial ++ pathrpmmppmpp) signsrpmmppmpp).any
      (fun tb => (endrpmmppmpp).all (fun g => g.check tb))) = true := by decide +kernel

def pathrppmmmpmp : List SFact := [(Bracket.fact (0,3,5) true),(Bracket.fact (0,3,6) true),(Bracket.fact (1,3,6) false),(Bracket.fact (1,3,7) false),(Bracket.fact (1,6,7) false),(Bracket.fact (3,6,7) true),(Bracket.fact (4,6,7) false),(Bracket.fact (3,5,6) true)]

def signsrppmmmpmp : List SignStep :=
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
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,3,5,7⟩ (Bracket.fact (6,5,7) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,3,7,9⟩ (Bracket.fact (6,7,9) true)]

def endrppmmmpmp : Option GeometricEnd := some (.cluster 0 3 1 5 6 7)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem signsrppmmmpmp_checked :
    ((replaySigns (initial ++ pathrppmmmpmp) signsrppmmmpmp).any
      (fun tb => (endrppmmmpmp).all (fun g => g.check tb))) = true := by decide +kernel

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
