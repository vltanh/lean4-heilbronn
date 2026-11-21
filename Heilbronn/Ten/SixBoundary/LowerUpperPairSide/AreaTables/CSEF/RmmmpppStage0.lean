module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCapacity

/-! The scalar stage CS_EF/rmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120403/1000000),(163687/250000)), ((109411/1000000),(147311/500000)), ((208509/500000),(88177/100000)), ((18881/25000),(907/1000)), ((109411/1000000),(147311/500000)), ((18881/25000),(242597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((486199/1000000),(211387/250000)), ((64421/500000),(508631/1000000)), ((384541/1000000),(317841/500000)), ((1267/3125),(722101/1000000)), ((336901/500000),(1)), ((12041/100000),(729711/1000000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  []

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact List.forall_mem_nil _

def clauses : List Clause :=
  []

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact List.forall_mem_nil _

theorem excluded (S : Setting a h b c e f X) (hc : Crosses (hull a h b c e f X) (X 1) (X 2) 2 4)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : False := by
  apply S.farther_not_inside hc true (i := 0) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (S.small_triangle_ceiling (by decide))
  exact ⟨(Bracket.read_sound hs (b := (0,2,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (2,9,8)) (sg := true) (by decide +kernel)), (Bracket.read_sound hs (b := (9,0,8)) (sg := true) (by decide +kernel))⟩


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmpppStage0
