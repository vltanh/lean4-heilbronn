module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.AreaCaps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarIntervals

/-! The scalar variables are the unsigned doubled areas of actual triples. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Pentagon (triangleCost areaTriangleOK)
open SignTrace Cover

def valid (t : Bracket) : Bool := decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10)

def number (t : Bracket) : ℕ := 100*t.1+10*t.2.1+t.2.2

def areaIndex (t : Bracket) : ℕ := number (t.fact true).1

def areaVars (V : ℕ → Point) (i : ℕ) : ℝ :=
  if i < 1000 then |Bracket.eval V (i/100,i/10%10,i%10)| else 0

section
variable {V : ℕ → Point}

theorem Domain.area_vars (S : Domain V) (i : ℕ) : 0 ≤ areaVars V i ∧ areaVars V i ≤ 1 := by
  unfold areaVars
  split_ifs with hi
  · refine ⟨abs_nonneg _,?_⟩
    have h := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V (i/100)) (V (i/10%10)) (V (i%10))
      (S.square_physical ⟨_,by omega⟩) (S.square_physical ⟨_,by omega⟩) (S.square_physical ⟨_,by omega⟩)
    change |Bracket.eval V (i/100,i/10%10,i%10)|/2 ≤ 1/2 at h
    linarith only [h]
  · norm_num

private theorem areaVars_number (t : Bracket) (h : valid t = true) :
    areaVars V (number t) = |t.eval V| := by
  rcases t with ⟨i,j,k⟩
  simp only [valid,Prod.fst,Prod.snd,decide_eq_true_eq] at h
  have hi : (100*i+10*j+k)/100 = i := by omega
  have hj : (100*i+10*j+k)/10%10 = j := by omega
  have hk : (100*i+10*j+k)%10 = k := by omega
  have hl : 100*i+10*j+k < 1000 := by omega
  simp [areaVars,number,hi,hj,hk,hl]

theorem areaVars_index (t : Bracket) (h : valid t = true) :
    areaVars V (areaIndex t) = |t.eval V| := by
  rcases t with ⟨a,b,c⟩
  obtain ⟨ha,hb,hc⟩ : a < 10 ∧ b < 10 ∧ c < 10 := of_decide_eq_true h
  simp only [areaIndex,Bracket.fact,orient]
  split_ifs
  · exact areaVars_number (a,b,c) h
  · rw [areaVars_number (b,c,a) (by simp [valid,ha,hb,hc])]
    simp [Bracket.eval,sarea_cycle]
  · rw [areaVars_number (c,a,b) (by simp [valid,ha,hb,hc])]
    simp only [Bracket.eval]
    rw [sarea_cycle (V b) (V c) (V a),sarea_cycle (V a) (V b) (V c)]
  · rw [areaVars_number (b,a,c) (by simp [valid,ha,hb,hc])]
    simp [Bracket.eval,sarea_swap₁₂ (V a) (V b),abs_neg]
  · rw [areaVars_number (a,c,b) (by simp [valid,ha,hb,hc])]
    simp [Bracket.eval,sarea_swap₂₃ (V a) (V b),abs_neg]
  · rw [areaVars_number (c,b,a) (by simp [valid,ha,hb,hc])]
    simp [Bracket.eval,sarea_swap₁₃ (V a) (V b),abs_neg]

theorem signed_areaVars_index (t : Bracket) (sg : Bool) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) (h : valid t = true) (hs : t.read tb = some sg) :
    sgArea sg (t.eval V) = areaVars V (areaIndex t) := by
  rw [sgArea_eq_abs (Bracket.read_sound ht hs),areaVars_index t h]

end

inductive Seed
  | cost (t : Bracket) (sg : Bool) (inside : List ℕ)
  | cap (t : Bracket) (sg : Bool) (src : CapSource)
  | floor (t : Bracket) (sg : Bool)

def Seed.triangle : Seed → Bracket
  | .cost t _ _ | .cap t _ _ | .floor t _ => t

def Seed.endpoint (b : Seed) (value : ℚ) : Endpoint :=
  ⟨areaIndex b.triangle,match b with | .cost .. | .floor .. => true | .cap .. => false,value⟩

def Seed.check (b : Seed) (tb : List SFact) (value : ℚ) : Bool :=
  valid b.triangle && (match b with
    | .cost t sg inside => areaTriangleOK tb t sg inside && decide (value ≤ triangleCost inside.length)
    | .cap t sg src => t.read tb == some sg && src.check t sg value
    | .floor t sg => t.read tb == some sg && cornerCapOK t (!sg) (-value))

theorem Core.seed_sound {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) tb)
    {b : Seed} {r : ℚ} (hc : b.check tb r = true) :
    (b.endpoint r).Holds (areaVars (TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) := by
  cases b with
  | cost t sg inside =>
    simp only [Seed.check,Seed.triangle,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,ite_true]
    rw [areaVars_index t hc.1]
    have hh : (r : ℝ) ≤ (triangleCost inside.length : ℝ) := by exact_mod_cast hc.2.2
    have ht' := S.domain.triangle_checked ht hc.2.1
    have hs := Pentagon.hasSign_sound ht (show Pentagon.hasSign tb t sg = true from
      by simp only [areaTriangleOK,Bool.and_eq_true] at hc; exact hc.2.1.1.2)
    exact hh.trans (by simpa only [sgArea_eq_abs hs] using ht')
  | cap t sg src =>
    simp only [Seed.check,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,Bool.false_eq_true,ite_false]
    rw [← signed_areaVars_index t sg ht hc.1 hc.2.1]
    exact S.area_cap hc.2.2
  | floor t sg =>
    simp only [Seed.check,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,Endpoint.Holds,ite_true]
    have hh := signed_areaVars_index t sg ht hc.1 hc.2.1
    have h := S.corner_cap hc.2.2
    rw [← hh]
    cases sg <;> norm_num [sgArea,Rat.cast_neg] at h ⊢ <;> linarith only [h]

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
