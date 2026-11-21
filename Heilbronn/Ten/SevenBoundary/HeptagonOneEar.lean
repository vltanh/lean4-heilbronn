module

public import Heilbronn.Ten.SevenBoundary.Heptagon

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Costs
public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Signs

/-! The all-interior heptagon cannot have one point in each of its three pieces. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Cert.Expr Cover SignTrace

private def Factor.valid (tb : List SFact) : Factor → Bool
  | .affine i => decide (i < 36)
  | .triangle t sg => decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10) && t.read tb == some sg
  | .quad j => decide (j = 5 ∨ j = 7 ∨ j = 8) &&
    Bracket.read (4,j,9) tb == some true && Bracket.read (j,2,9) tb == some true
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem factor_signs : ∀ sg : Bool,
    (if sg then factorsR1 else factorsR2).all (Factor.valid (provedSigns sg)) = true := by
  intro sg
  cases sg <;> decide +kernel

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => vertices a h b c d e f G O P
local notation "z" => physical a h b c d e f G O P

private theorem factor_nonneg (S : Setting a h b c d e f G O P) {tb : List SFact}
    (htb : AllHold (SFact.Holds V) tb) (factor : Factor) (hf : factor.valid tb = true) :
    0 ≤ factor.expr.eval (unitCoordinates z) := by
  cases factor with
  | affine i => exact S.affine_nonneg i (of_decide_eq_true hf)
  | triangle t sg =>
    simp only [Factor.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hf
    obtain ⟨⟨h₁,h₂,h₃⟩,hs⟩ := hf
    have hc := S.signed_area h₁ h₂ h₃ (Bracket.read_sound htb hs)
    cases sg <;> simp [Factor.expr,eval_tri,σ,sgArea] at hc ⊢ <;> linarith only [hc]
  | earLower =>
    have ha := S.lower_floor
    norm_num [Factor.expr,physical,σ] at *
    linarith only [ha]
  | earRight =>
    have ha := S.ear_products.2
    norm_num [Factor.expr,physical,σ,K] at *
    linarith only [ha]
  | earArea =>
    have ha := S.ear_area
    simp [Factor.expr,eval_tri,Bracket.eval,vertices,indexOrder,sevenConfig,sarea,σ]
    linarith only [ha]
  | quad j =>
    simp only [Factor.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hf
    obtain ⟨⟨hj,hE⟩,hC⟩ := hf
    have hquad := S.quad_floor hj
      (show OrientHolds true (Bracket.eval V (4,j,9)) from Bracket.read_sound htb hE)
      (show OrientHolds true (Bracket.eval V (j,2,9)) from Bracket.read_sound htb hC)
    norm_num [Factor.expr,eval_tri,Bracket.eval,σ]
    linarith only [hquad]
  | extra =>
    obtain ⟨⟨_,_,_,_,_,hc,hd,hde,_,_,_⟩,_,_⟩ := S.anchors
    norm_num [Factor.expr,eval_tri,Bracket.eval,vertices,indexOrder,sevenConfig,physical,sarea,σ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr S.height) (sub_nonneg.mpr hc.le),
      mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hde.le),hd]

/-- The two signs of DFP exhaust the placement with one point in each region. -/
theorem excluded (S : Setting a h b c d e f G O P) : False := by
  have hn := S.orient_ne (i := 3) (j := 5) (k := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have run (sg : Bool) (hs : OrientHolds sg (sarea (V 3) (V 5) (V 9))) : False := by
    have hsigns := provedSigns_hold S hs
    have hall := List.all_eq_true.mp (factor_signs sg)
    have hunit := unitCoordinates_mem S.box
    cases sg
    · exact rowR2_false _ hunit (fun q hq => factor_nonneg S hsigns q (hall q hq))
    · exact rowR1_false _ hunit (fun q hq => factor_nonneg S hsigns q (hall q hq))
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact run false hneg
  · exact run true hpos

/-- The count formulation of the same exclusion in the unordered heptagon. -/
theorem not_count {X Y Z : Point} (ha : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hsq : ∀ i, InOpenSquare (Heptagon.freePoints X Y Z i))
    (hm : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (hH : ∀ i, Nine.SevenBoundary.InHeptagon a h b c d e f (Heptagon.freePoints X Y Z i))
    (hcount : Heptagon.occupancies a h b c d e f X Y Z = (1,1,1)) : False := by
  simp only [Heptagon.occupancies,Prod.mk.injEq] at hcount
  obtain ⟨hg,ho,hp⟩ := hcount
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (hg.symm ▸ Nat.one_pos)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (ho.symm ▸ Nat.one_pos)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hp.symm ▸ Nat.one_pos)
  have hi := Heptagon.mem_labels.mp hi
  have hj := Heptagon.mem_labels.mp hj
  have hk := Heptagon.mem_labels.mp hk
  have hij := Heptagon.distinct_labels ha hm (by decide) (hH i) hi hj
  have hik := Heptagon.distinct_labels ha hm (by decide) (hH i) hi hk
  have hjk := Heptagon.distinct_labels ha hm (by decide) (hH j) hj hk
  exact excluded ⟨ha,heh,Heptagon.relabel_clearance hm hij hik hjk,hsq i,hsq j,hsq k,
    hH i,hH j,hH k,hi,hj,hk⟩

end
end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
