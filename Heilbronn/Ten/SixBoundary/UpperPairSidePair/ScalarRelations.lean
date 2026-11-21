module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Caps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Relations

/-! Interpret each scalar endpoint and each multiaffine relation in the actual configuration. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate ScalarTrace
open OneCorner.Pentagon (areaTriangleOK areaQuadOK triangleCost quadCost QuadLabels)
open OneCorner.LowerCentralSidePair (Domain Endpoint areaIndex areaVars valid Relation SignedPoly
  signed_areaVars_index)
open Nine.QuadrilateralHull (quadArea)

section
variable {W : ℕ → Point}

theorem cost_seed (S : Domain W) {tb : List SFact} (h : AllHold (SFact.Holds W) tb)
    (t : Bracket) (sg : Bool) (ps : List ℕ) (value : ℚ)
    (hc : areaTriangleOK tb t sg ps = true) (hv : valid t = true) (hs : t.read tb = some sg)
    (he : value = triangleCost ps.length) : (⟨areaIndex t,true,value⟩ : Endpoint).Holds (areaVars W) := by
  have hh := S.triangle_checked h hc
  rw [signed_areaVars_index t sg h hv hs] at hh
  simpa only [Endpoint.Holds,ite_true,he] using hh

theorem cap_seed {tb : List SFact} (h : AllHold (SFact.Holds W) tb)
    (t : Bracket) (sg : Bool) (cap : ℚ) (hv : valid t = true) (hs : t.read tb = some sg)
    (hc : sgArea sg (t.eval W) ≤ (cap : ℝ)) :
    (⟨areaIndex t,false,cap⟩ : Endpoint).Holds (areaVars W) := by
  rw [signed_areaVars_index t sg h hv hs] at hc
  exact hc

theorem zero_seed (lower : Bool) : (⟨0,lower,0⟩ : Endpoint).Holds (areaVars W) := by
  cases lower <;> simp [Endpoint.Holds,areaVars,Bracket.eval,sarea_self₁₂]

theorem equation_clause {tb : List SFact} (h : AllHold (SFact.Holds W) tb)
    (r : Relation) (sg : Bool) (he : r.equation = true)
    (hc : (r.index tb sg).isSome = true) :
    Clause.Holds (areaVars W) [(r.index tb sg).getD []] := by
  rcases hi : r.index tb sg with _ | v
  · simp [hi] at hc
  refine ⟨v,by simp,?_⟩
  cases sg
  · simp only [Relation.index,Bool.false_or,Bool.false_eq_true,ite_false,he,Bool.and_true] at hi
    split_ifs at hi
    rw [SignedPoly.index_sound h hi,SignedPoly.negate_eval,Relation.eq_zero_of_equation he]
    simp
  · simp only [Relation.index,Bool.true_or,Bool.and_true,ite_true] at hi
    split_ifs at hi
    rw [SignedPoly.index_sound h hi,Relation.eq_zero_of_equation he]

theorem quad_cost_clause (S : Domain W) {tb : List SFact} (h : AllHold (SFact.Holds W) tb)
    (q : QuadLabels) (ps : List ℕ) (alt : Bool)
    (hc : ((Relation.quad q ps alt).index tb true).isSome = true) :
    Clause.Holds (areaVars W) [((Relation.quad q ps alt).index tb true).getD []] := by
  rcases hi : (Relation.quad q ps alt).index tb true with _ | v
  · simp [hi] at hc
  refine ⟨v,by simp,?_⟩
  obtain ⟨a,b,c,d⟩ := q
  simp only [Relation.index,Bool.true_or,Bool.and_true,ite_true,Relation.premise] at hi
  split_ifs at hi with hq
  have hp := S.quad_checked h hq
  have hsum : sarea (W a) (W b) (W c)+sarea (W a) (W c) (W d) =
      sarea (W a) (W b) (W d)+sarea (W b) (W c) (W d) := by
    unfold sarea
    ring
  rw [SignedPoly.index_sound h hi]
  cases alt <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,quadArea] at hp ⊢ <;>
    linarith only [hp,hsum]

theorem signed_clause {tb : List SFact} (h : AllHold (SFact.Holds W) tb)
    (r : SignedPoly) (hpos : 0 ≤ r.evaluate W) (hc : (r.index tb).isSome = true) :
    Clause.Holds (areaVars W) [(r.index tb).getD []] := by
  rcases hi : r.index tb with _ | v
  · simp [hi] at hc
  refine ⟨v,by simp,?_⟩
  rw [SignedPoly.index_sound h hi]
  exact hpos

end

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- The barycentric reservations bound both signs of every actual cap-vertex test. -/
theorem Placement.barycentric_line (p : Placement a h b c e f X) (A B : Point) :
    let C₀ := sarea A B (c,0)
    let E₀ := sarea A B (1,e)
    let R₀ := sarea A B (X 2)
    min (3*C₀) (5*C₀) + min (3*E₀) (5*E₀) + min (3*R₀) (5*R₀) ≤ 11*sarea A B (X 3) ∧
      11*sarea A B (X 3) ≤ max (3*C₀) (5*C₀) + max (3*E₀) (5*E₀) + max (3*R₀) (5*R₀) := by
  obtain ⟨x,y,z,hx,hy,hz,hs,_,hline⟩ := p.barycentric
  have hh (r w : ℝ) (hl : 3 ≤ 11*w) (hu : 11*w ≤ 5) :
      min (3*r) (5*r) ≤ 11*w*r ∧ 11*w*r ≤ max (3*r) (5*r) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hr),
        (mul_le_mul_of_nonneg_right hu hr).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hr),
        (mul_le_mul_of_nonpos_right hl hr).trans (le_max_left _ _)⟩
  have h₁ := hh (sarea A B (1,e)) x (by linarith only [hx]) (by linarith only [hy,hz,hs])
  have h₂ := hh (sarea A B (c,0)) y (by linarith only [hy]) (by linarith only [hx,hz,hs])
  have h₃ := hh (sarea A B (X 2)) z (by linarith only [hz]) (by linarith only [hx,hy,hs])
  have h₄ := congrArg (fun r : ℝ => 11*r) (hline A B)
  dsimp only at h₄ ⊢
  constructor <;> linarith only [h₁.1,h₂.1,h₃.1,h₁.2,h₂.2,h₃.2,h₄]

end

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
