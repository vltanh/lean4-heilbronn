module

public import Heilbronn.Ten.OneCorner.TopTriple.Bounds
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Inward tests of the contact polygon and the inserted top vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)
open TwoLowerSideTop (coordinates physicalPoint)
open ThreeLowerTwoTop (top_edges)
open SidePairOppositeCentral (anchorSigns)

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Frame.lower_edges (S : Frame h c d f Y Z P Q R)
    (hy : InCell h c d f Y .lower) : 0 < sarea C D Y ∧ 0 < sarea D F Y ∧ 0 < sarea F H Y := by
  have a := anchorSigns S.anchors
  have neg {U V W : Point} (hs : sarea U V W < 0) : 0 < sarea U W V := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr hs
  have hco : 0 < sarea C D O := by rw [sarea_cycle O C D]; exact a.ocd
  have hch : 0 < sarea C D H := by rw [sarea_cycle H C D]; exact a.hcd
  have hdo : 0 < sarea D F O := by rw [sarea_cycle O D F]; exact a.odf
  have hdc : 0 < sarea D F C := by rw [sarea_cycle C D F]; exact a.cdf
  have hdh : 0 < sarea D F H := by rw [sarea_cycle H D F]; exact a.hdf
  have hfo : 0 < sarea F H O := by rw [sarea_cycle O F H]; exact neg a.ohf
  have hfc : 0 < sarea F H C := by
    rw [← sarea_cycle F H C]
    exact a.hcf
  exact ⟨interpolate hy (sg := true) hco.le (by simp [sarea_self₁₃,sgArea]) hch.le (Or.inl hco),
    interpolate hy (sg := true) hdo.le hdc.le hdh.le (Or.inl hdo),
    interpolate hy (sg := true) hfo.le hfc.le (by simp [sarea_self₂₃,sgArea]) (Or.inl hfo)⟩

/-- Inward tests along each outer edge inserted in the top cap, for a point
on the inward side of the contact chord. -/
theorem inserted_edges {A X : Point} (ha : C1Anchors h c d f)
    (hs : A ∈ unitSquare) (hp : InCell h c d f A .top)
    (hu : X.1 < 1) (hv : X.2 < 1) (hx : 0 ≤ sarea D F X) :
    0 < sarea D A X ∧ 0 < sarea A F X := by
  have hd := ha.2.1.trans_lt ha.2.2.1
  have hf := ha.2.2.2.2.1.trans_lt ha.2.2.2.2.2
  have p : 0 < sarea D A F := by rw [sarea_swap₂₃ D F]; exact neg_pos.mpr hp
  have a : (1-f)*sarea D A X = (1-A.1)*sarea D F X+(1-X.1)*sarea D A F := by
    unfold sarea
    ring
  have b : (1-d)*sarea A F X = (1-A.2)*sarea D F X+(1-X.2)*sarea D A F := by
    unfold sarea
    ring
  constructor
  · apply pos_of_mul_pos_right _ (sub_nonneg.mpr hf.le)
    rw [a]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.1) hx) (mul_pos (sub_pos.mpr hu) p)
  · apply pos_of_mul_pos_right _ (sub_nonneg.mpr hd.le)
    rw [b]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.2.2) hx) (mul_pos (sub_pos.mpr hv) p)

theorem Frame.top_pair_order (S : Frame h c d f Y Z P Q R) (hFPQ : 0 < sarea F P Q) :
    Q.1 < P.1 ∧ P.2 < Q.2 := by
  have px : f < P.1 := (TopPair.top_position S.anchors (S.square 2) S.topP).1
  have qx : f < Q.1 := (TopPair.top_position S.anchors (S.square 3) S.topQ).1
  have hp : P ∈ unitSquare := S.square 2
  have hq : Q ∈ unitSquare := S.square 3
  have s₂ : 0 < (Q.2-P.2)*(Q.1-f)-(P.1-Q.1)*(1-Q.2) := by
    have a : sarea F P Q = (Q.2-P.2)*(Q.1-f)-(P.1-Q.1)*(1-Q.2) := by unfold sarea; ring
    rwa [← a]
  have x : 0 < P.1-Q.1 := by
    by_contra! hn
    have eq : (P.1-f)*sarea D P Q+(1-P.1)*sarea F P Q = (P.1-Q.1)*sarea D P F := by
      dsimp [sarea]
      ring
    have pa : 0 < sarea D P F := by rw [sarea_swap₂₃ D F]; exact neg_pos.mpr S.topP
    linarith only [eq,mul_pos (sub_pos.mpr px) S.rayPQ,
      mul_nonneg (sub_nonneg.mpr hp.2.1) hFPQ.le,mul_nonpos_of_nonpos_of_nonneg hn pa.le]
  have y : 0 < Q.2-P.2 := by
    have m := mul_nonneg x.le (sub_nonneg.mpr hq.2.2.2)
    exact pos_of_mul_pos_left (by linarith only [s₂,m]) (sub_nonneg.mpr qx.le)
  exact ⟨sub_pos.mp x,sub_pos.mp y⟩

theorem Frame.top_pair_inward (S : Frame h c d f Y Z P Q R) (hFPQ : 0 < sarea F P Q)
    {X : Point} (hX : X ∈ unitSquare) (hbelow : 0 ≤ sarea D F X) : 0 < sarea P Q X := by
  have p := S.top_pair_order hFPQ
  have a : 0 < sarea P Q D := by rw [sarea_cycle D P Q]; exact S.rayPQ
  have b : 0 < sarea P Q F := by rw [sarea_cycle F P Q]; exact hFPQ
  by_cases hxf : X.1 ≤ f
  · have he : sarea P Q X = sarea P Q F+(Q.2-P.2)*(f-X.1)+(P.1-Q.1)*(1-X.2) := by
      dsimp [sarea]
      ring
    linarith only [he,b,mul_nonneg (sub_nonneg.mpr p.2.le) (sub_nonneg.mpr hxf),
      mul_nonneg (sub_nonneg.mpr p.1.le) (sub_nonneg.mpr hX.2.2.2)]
  · have hf : 0 < 1-f := sub_pos.mpr (S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2)
    have he : (1-f)*sarea P Q X = (X.1-f)*sarea P Q D+(1-X.1)*sarea P Q F+
        (P.1-Q.1)*sarea D F X := by
      dsimp [sarea]
      ring
    apply pos_of_mul_pos_right _ hf.le
    rw [he]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_not_ge hxf)) a)
        (mul_nonneg (sub_nonneg.mpr hX.2.1) b.le)) (mul_nonneg (sub_nonneg.mpr p.1.le) hbelow)

private theorem turnReverse {A B T : Point} (ht : sarea A B T < 0) : 0 < sarea A T B := by
  rw [sarea_swap₂₃]
  exact neg_pos.mpr ht

private theorem turnRotate {A B T : Point} (ht : 0 < sarea A B T) : 0 < sarea B T A := by
  rwa [sarea_cycle A B T]

private theorem turnRotateTwice {A B T : Point} (ht : 0 < sarea A B T) : 0 < sarea T A B :=
  turnRotate (turnRotate ht)

private theorem Frame.anchor_turns (S : Frame h c d f Y Z P Q R) :
    0 < sarea O C D ∧ 0 < sarea O C F ∧ 0 < sarea O C H ∧ 0 < sarea O D F ∧
      0 < sarea O D H ∧ 0 < sarea O F H ∧ 0 < sarea C D F ∧ 0 < sarea C D H ∧
      0 < sarea C F H ∧ 0 < sarea D F H := by
  have a := anchorSigns S.anchors
  exact ⟨a.ocd,a.ocf,turnReverse a.ohc,a.odf,turnReverse a.ohd,turnReverse a.ohf,a.cdf,
    turnRotate a.hcd,turnRotate a.hcf,turnRotate a.hdf⟩

private theorem top_turns {T : Point} (ha : C1Anchors h c d f) (hT : T ∈ unitSquare)
    (hp : InCell h c d f T .top) :
    0 < sarea O C T ∧ 0 < sarea O D T ∧ 0 < sarea O T F ∧ 0 < sarea O T H ∧
      0 < sarea C D T ∧ 0 < sarea C T F ∧ 0 < sarea C T H ∧
      0 < sarea D T F ∧ 0 < sarea D T H ∧ 0 < sarea T F H := by
  have t := top_edges ha hT hp
  have h := ha.1.trans_le ha.2.1
  have c := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have ty := ha.1.trans t.above_d
  have tx := ha.2.2.2.1.trans t.beyond_f
  have oct : 0 < sarea O C T := by simpa [sarea] using mul_pos c ty
  have oth : 0 < sarea O T H := by
    simpa only [sarea,sub_zero,mul_zero] using mul_pos tx h
  exact ⟨oct,t.od,turnReverse t.of_line,oth,t.cd,turnReverse t.cf,turnRotate t.hc,
    turnReverse t.df,turnRotate t.hd,turnRotateTwice t.fh⟩

theorem Frame.triangle_polygon (S : Frame h c d f Y Z P Q R) : IsConvexPolygon ![O,C,D,P,F,H] := by
  obtain ⟨ocd,ocf,och,odf,odh,ofh,cdf,cdh,cfh,dfh⟩ := S.anchor_turns
  obtain ⟨ocp,odp,opf,oph,cdp,cpf,cph,dpf,dph,pfh⟩ := top_turns S.anchors (S.square 2) S.topP
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk
  all_goals assumption

theorem Frame.quad_polygon (S : Frame h c d f Y Z P Q R) (turn : 0 < sarea F P Q) :
    IsConvexPolygon ![O,C,D,P,Q,F,H] := by
  obtain ⟨ocd,ocf,och,odf,odh,ofh,cdf,cdh,cfh,dfh⟩ := S.anchor_turns
  obtain ⟨ocp,odp,opf,oph,cdp,cpf,cph,dpf,dph,pfh⟩ := top_turns S.anchors (S.square 2) S.topP
  obtain ⟨ocq,odq,oqf,oqh,cdq,cqf,cqh,dqf,dqh,qfh⟩ := top_turns S.anchors (S.square 3) S.topQ
  have o : O ∈ unitSquare := S.domain.square_physical 0
  have e : C ∈ unitSquare := S.domain.square_physical 2
  have f' : H ∈ unitSquare := S.domain.square_physical 1
  have o' : 0 < sarea D F O := turnRotate odf
  have c' : 0 < sarea D F C := turnRotate cdf
  have h' : 0 < sarea D F H := dfh
  have opq : 0 < sarea O P Q := turnRotateTwice (S.top_pair_inward turn o o'.le)
  have cpq : 0 < sarea C P Q := turnRotateTwice (S.top_pair_inward turn e c'.le)
  have hpq : 0 < sarea P Q H := S.top_pair_inward turn f' h'.le
  have pqf : 0 < sarea P Q F := turnRotate turn
  have dpq := S.rayPQ
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk
  all_goals assumption

end

end Heilbronn.Ten.OneCorner.TopTriple
