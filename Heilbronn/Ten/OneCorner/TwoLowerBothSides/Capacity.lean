module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.CapacityBounds
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors

/-! An occupied triangle at capacity forces the missing outside edge sign. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Pentagon (labelsOK labelsOK_sound areaTriangleOK insideEither insideEither_sound hasSign hasSign_sound
  triangleCost atLabels)
open TwoLowerSideTop (coordinates physicalPoint)
open Cover SignTrace

def capacityLimitOK (m : Model) (t : Bracket) (n : ℕ) : Bool :=
  (n == 1 && smallTri m t) || (n == 2 && mediumTri m t) || n == 3

def edgeOutOK (tb : List SFact) (c : CapacityStep) (sg : Bool) : Bool :=
  let (a,b,d) := c.hull
  let r := c.candidate
  ((c.target == orient a b r (!sg)) && hasSign tb (b,d,r) sg && hasSign tb (d,a,r) sg) ||
  ((c.target == orient b d r (!sg)) && hasSign tb (d,a,r) sg && hasSign tb (a,b,r) sg) ||
  ((c.target == orient d a r (!sg)) && hasSign tb (a,b,r) sg && hasSign tb (b,d,r) sg)

def capacityOK (m : Model) (tb : List SFact) (c : CapacityStep) : Bool :=
  let (a,b,d) := c.hull
  labelsOK (a::b::d::c.candidate::c.inside) &&
  capacityLimitOK m c.hull c.inside.length &&
  c.inside.all (insideEither tb c.hull) &&
  ((hasSign tb c.hull true && edgeOutOK tb c true) ||
    (hasSign tb c.hull false && edgeOutOK tb c false))

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem no_four (S : Core h c d f Y Z P Q R m) {a b c r : ℕ} {ps : List ℕ}
    (hsize : ps.length = 3) (hlt : ∀ j ∈ a::b::c::r::ps, j < 10)
    (hnd : (a::b::c::r::ps).Nodup)
    (hr : InsideTriangle (V r) (V a) (V b) (V c))
    (hin : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) : False := by
  rcases ps with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨p,ps⟩⟩⟩⟩
  all_goals try simp at hsize
  have hm := S.toLowerFrame.selection [a,b,c,r,u,v,w] (by simp) hlt hnd
  let W : Fin 4 → Point := ![V r,V u,V v,V w]
  have he : atLabels V [a,b,c,r,u,v,w] = Nine.CornerFamilies.sevenConfig (V a) (V b) (V c) W := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  have hA := S.toLowerFrame.square_physical ⟨a,hlt _ (by simp)⟩
  have hB := S.toLowerFrame.square_physical ⟨b,hlt _ (by simp)⟩
  have hC := S.toLowerFrame.square_physical ⟨c,hlt _ (by simp)⟩
  have hg := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c) hA hB hC
  have hroot : (11/5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hp (i : Fin 4) : InsideTriangle (W i) (V a) (V b) (V c) := by
    fin_cases i
    · exact hr
    · exact hin u (by simp)
    · exact hin v (by simp)
    · exact hin w (by simp)
  rcases hr with hr | hr
  · have hh := TriangleOccupancy.fourInteriorPointBound (V a) (V b) (V c) W (by norm_num)
      (fun i => Nine.CornerFamilies.inside_ccw (hp i) (inTri_pos hr)) hm
    linarith only [hg,hroot,hh]
  · have hm' : 93/2000 ≤ minTriangleArea (Nine.CornerFamilies.sevenConfig (V a) (V c) (V b) W) :=
      min_sub' hm _ (![0,2,1,3,4,5,6] : Fin 7 → Fin 7) ![0,2,1,3,4,5,6]
        (by decide) (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    have hh := TriangleOccupancy.fourInteriorPointBound (V a) (V c) (V b) W (by norm_num)
      (fun i => Nine.CornerFamilies.inside_ccw (Or.symm (hp i)) (inTri_pos hr)) hm'
    rw [triangleArea_swap₂₃] at hh
    linarith only [hg,hroot,hh]

private theorem no_fit (S : Core h c d f Y Z P Q R m) {a b c r : ℕ} {ps : List ℕ}
    (hlt : ∀ j ∈ a::b::c::r::ps, j < 10) (hnd : (a::b::c::r::ps).Nodup)
    (hn : capacityLimitOK m (a,b,c) ps.length = true)
    (hr : InsideTriangle (V r) (V a) (V b) (V c))
    (hps : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) : False := by
  simp only [capacityLimitOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hn
  have hIn : ∀ j ∈ r::ps, InsideTriangle (V j) (V a) (V b) (V c) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hr
    · exact hps j hj
  rcases hn with (⟨hlen,he⟩ | ⟨hlen,he⟩) | hlen
  · have hh := S.triangle_cost (ps := r::ps) (by simp [hlen]) hlt hnd hIn
    have hs := S.small_area he
    change |sarea (V a) (V b) (V c)| < _ at hs
    norm_num [triangleCost,hlen] at hh
    linarith only [hs,hh]
  · have hh := S.triangle_cost (ps := r::ps) (by simp [hlen]) hlt hnd hIn
    have hs := S.medium_area he
    change |sarea (V a) (V b) (V c)| < _ at hs
    norm_num [triangleCost,hlen] at hh
    linarith only [hs,hh]
  · exact no_four S hlen hlt hnd hr hps

private theorem triangle_of_edges {A B C R : Point} {sg : Bool}
    (ha : OrientHolds sg (sarea A B R)) (hb : OrientHolds sg (sarea B C R))
    (hc : OrientHolds sg (sarea C A R)) : InsideTriangle R A B C := by
  cases sg
  · right
    refine ⟨?_,?_,?_⟩
    · rw [sarea_swap₁₂ C A,neg_pos]
      exact hc
    · rw [sarea_swap₁₂ B C,neg_pos]
      exact hb
    · rw [sarea_swap₁₂ A B,neg_pos]
      exact ha
  · exact Or.inl ⟨ha,hb,hc⟩

private theorem other_sign {v : ℝ} (hn : v ≠ 0) {sg : Bool}
    (hc : OrientHolds sg v → False) : OrientHolds (!sg) v := by
  rcases lt_or_gt_of_ne hn with h | h <;> cases sg
  · exact (hc h).elim
  · exact h
  · exact h
  · exact (hc h).elim

theorem Core.capacity_sound (S : Core h c d f Y Z P Q R m) {tb : List SFact} {cut : CapacityStep}
    (ht : AllHold (SFact.Holds V) tb) (hc : capacityOK m tb cut = true) :
    SFact.Holds V cut.target := by
  rcases cut with ⟨⟨a,b,c⟩,ps,r,target⟩
  simp only [capacityOK,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨hl,hn⟩,hps⟩,hedges⟩ := hc
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hl
  have too_many (hmem : InsideTriangle (V r) (V a) (V b) (V c)) : False :=
    no_fit S hlt hnd hn hmem (fun j hj => insideEither_sound ht (hps j hj))
  have nz (j k : ℕ) (hj : j ∈ [a,b,c]) (hk : k ∈ [a,b,c]) (hjk : j ≠ k) : sarea (V j) (V k) (V r) ≠ 0 := by
    have hnp : ([a,b,c,r] : List ℕ).Nodup :=
      hnd.sublist (List.prefix_append ..).sublist
    have hne : ∀ j ∈ [a,b,c], j ≠ r := by
      simp [List.nodup_cons] at hnp
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl <;> tauto
    have valid (u : ℕ) (hu : u ∈ [a,b,c]) : u < 10 := by
      apply hlt u
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu ⊢
      rcases hu with rfl | rfl | rfl <;> simp
    exact S.toLowerFrame.nonzero (valid j hj) (valid k hk) (hlt r (by simp))
      hjk (hne k hk) (hne j hj)
  have abc : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    simp [List.nodup_cons] at hnd
    exact ⟨hnd.1.1,hnd.2.1.1,Ne.symm hnd.1.2.1⟩
  have finish (sg : Bool) (h : edgeOutOK tb ⟨(a,b,c),ps,r,target⟩ sg = true) :
      SFact.Holds V target := by
    simp only [edgeOutOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with (⟨⟨rfl,hb⟩,hc⟩ | ⟨⟨rfl,hc⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
    · exact Bracket.fact_intro (a,b,r) (!sg) (other_sign
        (nz a b (by simp) (by simp) abc.1)
        (fun ha => too_many (triangle_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (b,c,r) (!sg) (other_sign
        (nz b c (by simp) (by simp) abc.2.1)
        (fun hb => too_many (triangle_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (c,a,r) (!sg) (other_sign
        (nz c a (by simp) (by simp) abc.2.2)
        (fun hc => too_many (triangle_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hc)))
  rcases hedges with h | h
  · exact finish true h.2
  · exact finish false h.2

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
