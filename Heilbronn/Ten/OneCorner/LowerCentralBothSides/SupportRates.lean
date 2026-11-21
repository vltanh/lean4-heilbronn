module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.AreaRelations
public import Heilbronn.Ten.Hulls.QuadrilateralSupport

/-! Exact support rates for the observed occupancy of opposite ears. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair
open Pentagon (QuadLabels labelsOK areaQuadOK areaTriangleOK triangleCost hasSign hasSign_sound quadConvex_sound)
open Nine.QuadrilateralHull (ConvexQuad quadArea)
local notation "σ₀" => (93/1000 : ℝ)

inductive QuadRate
  | standard (i : Fin 3)
  | opposite (first second : List ℕ) (rate : ℚ)

def QuadRate.value : QuadRate → ℚ
  | .standard i => supportRate i
  | .opposite _ _ rate => rate

def QuadRate.check (r : QuadRate) (tb : List SFact) (q : QuadLabels) (ps : List ℕ) (sg : Bool) : Bool :=
  match r,q with
  | .standard i,q => (Relation.supportQuad q ps sg i).premise tb
  | .opposite first second rate,(a,b,c,d) =>
    let α := triangleCost first.length/(93/1000)
    let β := triangleCost second.length/(93/1000)
    areaTriangleOK tb (a,c,d) sg first && areaTriangleOK tb (b,c,d) sg second &&
      decide (0 ≤ rate ∧ 0 < α ∧ (rate-α-β)^2 ≤ 4*α*β)


section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.quad_rate (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c d : ℕ} {ps : List ℕ} {sg : Bool} {r : QuadRate}
    (hq : areaQuadOK tb (a,b,c,d) sg ps = true) (hc : r.check tb (a,b,c,d) ps sg = true) :
    (r.value : ℝ)*σ₀*(sgArea sg (sarea (V a) (V b) (V d))-sgArea sg (sarea (V a) (V c) (V d))) ≤
      sgArea sg (sarea (V a) (V b) (V c))*sgArea sg (sarea (V a) (V b) (V d)) := by
  cases r with
  | standard i =>
    have h := S.domain.quad_support (a := a) (b := b) (c := c) (d := d) (i := i) (sg := sg) (ps := ps) ht hc
    simpa [QuadRate.value] using h
  | opposite first second rate =>
    simp only [QuadRate.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨ha,hb⟩,h⟩ := hc
    have fa := S.domain.triangle_checked ht ha
    have fb := S.domain.triangle_checked ht hb
    let k := (triangleCost first.length : ℝ)/σ₀
    let l := (triangleCost second.length : ℝ)/σ₀
    have hq₀ : 0 ≤ (rate : ℝ) := by exact_mod_cast h.1
    have hk : 0 < k := by
      have hk' : (0 : ℝ) < ((triangleCost first.length/(93/1000) : ℚ) : ℝ) := Rat.cast_pos.mpr h.2.1
      simpa [k,Rat.cast_div] using hk'
    have hd : ((rate : ℝ)-k-l)^2 ≤ 4*k*l := by
      have he : (((rate-triangleCost first.length/(93/1000)-triangleCost second.length/(93/1000))^2 : ℚ) : ℝ)
          ≤ ((4*(triangleCost first.length/(93/1000))*(triangleCost second.length/(93/1000)) : ℚ) : ℝ) :=
        Rat.cast_le.mpr h.2.2
      simpa [k,l,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_sub] using he
    have quad := (quad_holds ht hq).2.1
    have hf : (rate : ℝ)*σ₀*
        (sarea (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V d)) -
          sarea (orientedPoint sg (V a)) (orientedPoint sg (V c)) (orientedPoint sg (V d))) ≤
        sarea (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V c)) *
        sarea (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V d)) := by
      apply QuadrilateralSupport.opposite_areas_core (k := k) (l := l) (by norm_num) quad hq₀ hk hd
      · simpa [k,orientedPoint_area,Bracket.eval,div_mul_cancel₀ _ (by norm_num : σ₀ ≠ 0)] using fa
      · simpa [l,orientedPoint_area,Bracket.eval,div_mul_cancel₀ _ (by norm_num : σ₀ ≠ 0)] using fb
    simpa [QuadRate.value,orientedPoint_area] using hf

end

inductive SupportProof
  | pentagon (p : PentagonLabels) (sg : Bool)
  | quad (q : QuadLabels) (ps : List ℕ) (sg : Bool) (rate : QuadRate)

def SupportProof.view : SupportProof → Bracket × Bracket × Bracket × Bool × ℚ
  | .pentagon (a,b,_,d,e) sg => ((a,b,e),(a,d,e),(a,b,d),sg,11*(93/1000))
  | .quad (a,b,c,d) _ sg rate => ((a,b,d),(a,b,c),(a,c,d),sg,rate.value*(93/1000))

def SupportProof.step (p : SupportProof) : SupportStep :=
  let (x,y,z,_,r) := p.view
  ⟨areaIndex x,areaIndex y,areaIndex z,r⟩

def SupportProof.check (p : SupportProof) (tb : List SFact) : Bool :=
  let (x,y,z,sg,_) := p.view
  ((match p with
    | .pentagon q sg => (Relation.supportPent q sg).premise tb
    | .quad q ps sg rate => areaQuadOK tb q sg ps && rate.check tb q ps sg) &&
    ([x,y,z].all fun t => valid t && t.read tb == some sg))

theorem Core.support_proof {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {p : SupportProof} (hc : p.check tb = true) :
    0 ≤ p.step.polynomial.eval (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))) := by
  have hge : (let (x,y,z,s,r) := p.view
    (r : ℝ)*(sgArea s (x.eval (physicalPoint (coordinates h c d f Y Z P Q R))) -
      sgArea s (z.eval (physicalPoint (coordinates h c d f Y Z P Q R)))) ≤
    sgArea s (x.eval (physicalPoint (coordinates h c d f Y Z P Q R))) *
      sgArea s (y.eval (physicalPoint (coordinates h c d f Y Z P Q R)))) := by
    cases p with
    | pentagon q sg =>
      obtain ⟨a,b,c,d,e⟩ := q
      simp only [SupportProof.check,SupportProof.view,Relation.premise,Bool.and_eq_true] at hc
      norm_num [SupportProof.view,Bracket.eval,Rat.cast_mul]
      have h := S.domain.pentagon_support ht hc.1.1 hc.1.2
      norm_num at h
      exact h
    | quad q ps sg rate =>
      obtain ⟨a,b,c,d⟩ := q
      simp only [SupportProof.check,SupportProof.view,Bool.and_eq_true] at hc
      have h := S.quad_rate ht hc.1.1 hc.1.2
      norm_num [SupportProof.view,Bracket.eval,Rat.cast_mul]
      simpa only [mul_comm] using h
  rcases he : p.view with ⟨x,y,z,sg,r⟩
  simp only [SupportProof.check,he,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true,beq_iff_eq] at hc
  rw [he] at hge
  dsimp only at hge
  rw [signed_areaVars_index _ _ ht hc.2.1.1 hc.2.1.2,
    signed_areaVars_index _ _ ht hc.2.2.1.1 hc.2.2.1.2,
    signed_areaVars_index _ _ ht hc.2.2.2.1 hc.2.2.2.2] at hge
  norm_num [SupportProof.step,he,SupportStep.polynomial,IntervalCertificate.Polynomial.eval]
  linarith only [hge]

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
