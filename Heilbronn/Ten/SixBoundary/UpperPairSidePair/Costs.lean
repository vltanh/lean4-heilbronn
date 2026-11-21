module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Signs
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs
public import Heilbronn.Ten.IntervalCertificate

/-! Occupancy costs and coordinate bounds for the IIRR sign and scalar tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Normalization IntervalCertificate
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open TwoLowerSide (physical vertices)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X

open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open Cover SignTrace

def initialBox : Box :=
  [(930/5123,42883/71000),(1037/10000,213/907),(93/250,77/125),
    (6940/8963,907/1000),(1037/10000,77/125),(6940/8963,1),
    (476439/4193000,907/1000),(930/5123,907/1000),(476439/4193000,907/1000),
    (930/5123,907/1000),(183/200,1),(930/5123,72649/157000),
    (1521/2200,1231/1375),(131667630/505091939,464971/863500)]

theorem Placement.initialBox_holds (p : Placement a h b c e f X) :
    initialBox.Holds (coords a h b c e f X) := by
  intro i
  by_cases hi : i < 14
  · let j : Fin 14 := ⟨i,hi⟩
    change ((initialBox.lower j : ℚ) : ℝ) ≤ coords a h b c e f X j ∧
      coords a h b c e f X j ≤ (initialBox.upper j : ℝ)
    have hlo (k : Fin 14) : initialBox.lower k = originalLower k := by fin_cases k <;> rfl
    have hhi (k : Fin 14) : initialBox.upper k = originalUpper k := by fin_cases k <;> rfl
    rw [hlo,hhi]
    simpa [coords,j.isLt] using p.initial_box j
  · unfold Box.lower Box.upper coords
    have hn : initialBox[i]? = none := List.getElem?_eq_none (by simpa [initialBox] using hi)
    simp [hi,List.getD_eq_getElem?_getD,hn]

theorem Placement.actual_square (p : Placement a h b c e f X) (i : Fin 10) : V i ∈ unitSquare := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,ha.le.trans hae,heh.trans hh.le⟩
  · exact ⟨hb.le.trans hbf,hfc.trans hc.le,zero_le_one,le_rfl⟩
  · exact p.square 0
  · exact p.square 1
  · exact p.square 2
  · exact p.square 3

theorem Placement.domain (p : Placement a h b c e f X) : Domain (vertices a h b c e f X) := by
  have he : (fun i : Fin 10 => vertices a h b c e f X i.val) = V := by
    funext i
    simp only [vertices,Nat.mod_eq_of_lt i.isLt,Fin.eta]
  constructor
  · rw [he]
    exact p.clearance
  · intro i
    change ((fun k : Fin 10 => vertices a h b c e f X k.val) i) ∈ unitSquare
    rw [he]
    exact p.actual_square i

/-- A clustered triple inside a triangle in the square violates the clearance. -/
theorem Placement.cluster_false (p : Placement a h b c e f X)
    (i j k q r t : Fin 10) (hinj : Function.Injective ![i,j,k,q,r,t])
    (hQ : InTriangle (V q) (V i) (V j) (V k))
    (hR : InTriangle (V r) (V i) (V j) (V k))
    (hT : InTriangle (V t) (V i) (V j) (V k))
    (hr : InTriangle (V r) (V i) (V j) (V q))
    (ht : InTriangle (V t) (V i) (V j) (V q)) : False := by
  have hn : ¬ Nine.CornerFamilies.Distributed (V i) (V j) (V k) (V q) (V r) (V t) :=
    fun hd => hd.2.2.2.1.1 ⟨Or.inl hr, Or.inl ht⟩
  have hu := ClusteredTriangle.minTriangleArea_lt_of_clustered
    (Or.inl hQ) (Or.inl hR) (Or.inl hT) hn
  have hl : (93/2000 : ℝ) ≤ minTriangleArea ![V i,V j,V k,V q,V r,V t] :=
    min_sub p.clearance _ ![i,j,k,q,r,t] (by decide) hinj (fun m => by fin_cases m <;> rfl)
  have hs := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare _ _ _
    (p.actual_square i) (p.actual_square j) (p.actual_square k)
  linarith only [hu,hl,hs]

theorem same_plucker_sign_false (W : ℕ → Point) (r : Plucker) (sg : Bool)
    (h₁ : OrientHolds sg (r.first.eval W)) (h₂ : OrientHolds sg (r.second.eval W))
    (h₃ : OrientHolds sg (r.third.eval W)) : False := by
  have h := r.relation W
  cases sg <;> simp [OrientHolds] at h₁ h₂ h₃ <;> linarith only [h,h₁,h₂,h₃]

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
