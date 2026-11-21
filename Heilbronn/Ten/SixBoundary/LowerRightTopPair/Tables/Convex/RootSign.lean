module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.RootCoordinates

/-! The occupied-triangle test that fixes the sign of `BPQ` at the convex root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex

open Cover SignTrace IntervalCertificate
open LowerUpperPairSide (physical pointAt)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X
local notation "P" => X 0
local notation "Q" => X 1
local notation "B" => ((b,0) : Point)
local notation "C" => ((c,0) : Point)

def bcq : Polynomial := [(1,[2,9]),(-1,[1,9])]

theorem root_bcq_cap (S : Setting a h b c e f X)
    (ht : 0 < sarea (f,1) (X 2) (X 3)) :
    sarea B C Q ≤ 26014248671/100000000000 := by
  have hb := RootCoordinates.final_holds S ht (by simp [AllHold,Context0.given])
  have hcap := bcq.le_of_corners (by decide +kernel) RootCoordinates.final.lower
    RootCoordinates.final.upper phys (26014248671/100000000000) (fun i _ => hb i)
    (by decide +kernel)
  norm_num [bcq,IntervalCertificate.Polynomial.eval,physical,sarea] at hcap ⊢
  nlinarith only [hcap]

theorem root_bpq_negative (S : Setting a h b c e f X)
    (ht : 0 < sarea (f,1) (X 2) (X 3)) : SFact.Holds W (Bracket.fact (1,6,7) false) := by
  apply Bracket.fact_intro
  change sarea B P Q < 0
  by_contra! h
  have hs := Context0.facts_hold S ht (by simp [AllHold,Context0.given])
  have hBCP : 0 < sarea B C P :=
    Bracket.read_sound hs (b := (1,2,6)) (sg := true) (by decide +kernel)
  have hCQP : 0 < sarea C Q P :=
    Bracket.read_sound hs (b := (2,7,6)) (sg := true) (by decide +kernel)
  have hn : sarea B P Q ≠ 0 := S.domain.nonzero (a := 1) (b := 6) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQBP : 0 < sarea Q B P := by rw [← sarea_cycle Q B P]; exact lt_of_le_of_ne h hn.symm
  let hi : InTriangle P B C Q := ⟨hBCP,hCQP,hQBP⟩
  have hc := S.domain.triangle_cost (a := 1) (b := 2) (c := 7) (ps := [6])
    (by decide) (by decide) (by decide) (fun j hj => by
      simp only [List.mem_singleton] at hj
      subst j
      exact Or.inl hi)
  change (↑(OneCorner.Pentagon.triangleCost 1) : ℝ) ≤ |sarea B C Q| at hc
  rw [abs_of_pos (inTri_pos hi)] at hc
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at hc
  linarith only [hc,root_bcq_cap S ht]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex
