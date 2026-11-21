module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.CoarseBox
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations

/-! Box-corner bounds for the unsigned triangle areas in the scalar ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace IntervalCertificate
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index valid)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "u" => physical a h b c e f X

theorem box_seed {box : Box} (hbox : box.Holds u)
    {tb : List SFact} (hs : AllHold (SFact.Holds W) tb)
    (t : Bracket) (sg lower : Bool) (p : Polynomial) (v : ℚ)
    (ht : valid t = true) (hr : t.read tb = some sg)
    (hp : p.multiaffine = true)
    (he : p.eval u = sgArea (if lower then !sg else sg) (t.eval W))
    (hc : (endpoints box.lower box.upper p.support).all
      (fun z => decide (p.cornerValue z ≤ if lower then -v else v)) = true) :
    (⟨areaIndex t,lower,v⟩ : Endpoint).Holds (areaVars W) := by
  have hb := p.le_of_corners hp box.lower box.upper u (if lower then -v else v) (fun i _ => hbox i) hc
  rw [he] at hb
  have ht' := signed_areaVars_index t sg hs ht hr
  cases lower
  · simp only [Bool.false_eq_true,ite_false,ht'] at hb
    exact hb
  · have hneg : sgArea (!sg) (t.eval W) = -sgArea sg (t.eval W) := by cases sg <;> simp [sgArea]
    simp only [ite_true,hneg,ht',Rat.cast_neg,neg_le_neg_iff] at hb
    exact hb

theorem box_sign {box : Box} (S : Setting a h b c e f X) (hbox : box.Holds u)
    (t : Bracket) (sg : Bool) (p : Polynomial) (v : ℚ)
    (ht : valid t = true) (hab : t.1 ≠ t.2.1) (hbc : t.2.1 ≠ t.2.2) (hac : t.1 ≠ t.2.2)
    (hp : p.multiaffine = true) (he : p.eval u = sgArea (!sg) (t.eval W))
    (hc : (endpoints box.lower box.upper p.support).all (fun z => decide (p.cornerValue z ≤ v)) = true)
    (hn : v < 93/1000) : SFact.Holds W (t.fact sg) := by
  have h := p.le_of_corners hp box.lower box.upper u v (fun i _ => hbox i) hc
  have hsmall : (v : ℝ) < ((93/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hn
  norm_num at hsmall
  have hh : (93/1000 : ℝ) ≤ |t.eval W| := by
    simp only [valid,decide_eq_true_eq] at ht
    exact S.domain.abs_clearance ht.1 ht.2.1 ht.2.2 hab hbc hac
  rw [he] at h
  apply Bracket.fact_intro
  cases sg <;> simp [sgArea,OrientHolds] at h ⊢
  · by_contra! hn
    rw [abs_of_nonneg hn] at hh
    linarith only [h,hsmall,hh]
  · by_contra! hn
    rw [abs_of_nonpos hn] at hh
    linarith only [h,hsmall,hh]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
