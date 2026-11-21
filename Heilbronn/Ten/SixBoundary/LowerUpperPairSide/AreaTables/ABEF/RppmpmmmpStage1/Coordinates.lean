module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_EF/rppmpmmmp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((34849/125000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(90151/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5]), ((-1),[0]), ((-97701/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(97701/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((67061/250000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(182939/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((43159/62500),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(43159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((660023/1000000),[]), ((1),[3, 12])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(339977/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((43159/62500),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(19341/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((64041/100000),[]), ((1),[3, 8])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(35959/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-39537/125000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(39537/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-112979/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(112979/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-153679/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(153679/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-318367/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(318367/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor18 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((431057/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),false,(431057/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-488173/800000),[2]), ((488173/800000),[1]), ((4165093/4000000),[2, 11]), ((-4165093/4000000),[1, 11])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 9) (d := 8) (e := 4) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((3049/10000) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (2,8,9),true,(163013/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((4037/10000) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 9) (W 8) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      have hl := exported_hold S hbox hs (⟨areaIndex (1,4,8),true,(153679/500000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at hl
      rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hl
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hl
      have hu := exported_hold S hbox hs (⟨areaIndex (2,4,8),false,(293267/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hu
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
      have hg : (14091/1000000) ≤ sarea (W 1) (W 2) (W 4) - sarea (W 1) (W 2) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
      exact PentagonSupport.ear_product_bound hp (u := (3049/10000)) (v := (4037/10000))
        (w := (3049/10000)) (g := (14091/1000000)) h0 h1 h2 (by norm_num) (fun _ => hg)
  have hb := exported_hold S hbox hs (⟨areaIndex (1,4,8),false,(431057/1000000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (1,2,4)) := by
    rw [signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (1,2,4))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]

theorem factors_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S hbox hs,
   factor1_nonneg S hbox hs,
   factor2_nonneg S hbox hs,
   factor3_nonneg S hbox hs,
   factor4_nonneg S hbox hs,
   factor5_nonneg S hbox hs,
   factor6_nonneg S hbox hs,
   factor7_nonneg S hbox hs,
   factor8_nonneg S hbox hs,
   factor9_nonneg S hbox hs,
   factor10_nonneg S hbox hs,
   factor11_nonneg S hbox hs,
   factor12_nonneg S hbox hs,
   factor13_nonneg S hbox hs,
   factor14_nonneg S hbox hs,
   factor15_nonneg S hbox hs,
   factor16_nonneg S hbox hs,
   factor17_nonneg S hbox hs,
   factor18_nonneg S hbox hs,
   factor19_nonneg S hbox hs,
   factor20_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(60931/500000)⟩, ⟨0,2,true,(235559/500000)⟩,
   ⟨1,0,false,(259559/1000000)⟩, ⟨2,5,true,(256333/500000)⟩,
   ⟨3,13,true,(60931/500000)⟩, ⟨4,4,false,(118369/250000)⟩,
   ⟨5,2,false,(17631/20000)⟩, ⟨6,3,false,(111279/125000)⟩]

def state0 : Box := [((60931/500000),(259559/1000000)), ((59211/500000),(61481/125000)), ((235559/500000),(17631/20000)), ((42197/100000),(111279/125000)), ((59211/500000),(118369/250000)), ((256333/500000),(192247/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((134801/500000),(673381/1000000)), ((14779/50000),(117109/200000)), ((42161/100000),(907/1000)), ((558353/1000000),(449877/500000)), ((71/100),(1)), ((60931/500000),(281007/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,13,false,(108139/200000)⟩, ⟨8,5,false,(932059/1000000)⟩,
   ⟨9,9,false,(573283/1000000)⟩, ⟨10,1,true,(12633/100000)⟩,
   ⟨11,11,false,(88031/100000)⟩, ⟨12,8,true,(280741/1000000)⟩,
   ⟨13,9,true,(149557/500000)⟩, ⟨14,8,false,(66649/100000)⟩]

def state1 : Box := [((60931/500000),(259559/1000000)), ((12633/100000),(61481/125000)), ((235559/500000),(17631/20000)), ((42197/100000),(111279/125000)), ((59211/500000),(118369/250000)), ((256333/500000),(932059/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((280741/1000000),(66649/100000)), ((149557/500000),(573283/1000000)), ((42161/100000),(907/1000)), ((558353/1000000),(88031/100000)), ((71/100),(1)), ((60931/500000),(108139/200000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨15,10,true,(213363/500000)⟩, ⟨16,11,true,(142073/250000)⟩,
   ⟨17,1,false,(118369/250000)⟩, ⟨17,4,true,(12633/100000)⟩,
   ⟨18,3,true,(42579/100000)⟩, ⟨0,0,true,(61571/500000)⟩,
   ⟨0,2,true,(48463/100000)⟩, ⟨1,0,false,(257537/1000000)⟩]

def state2 : Box := [((61571/500000),(257537/1000000)), ((12633/100000),(118369/250000)), ((48463/100000),(17631/20000)), ((42579/100000),(111279/125000)), ((12633/100000),(118369/250000)), ((256333/500000),(932059/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((280741/1000000),(66649/100000)), ((149557/500000),(573283/1000000)), ((213363/500000),(907/1000)), ((142073/250000),(88031/100000)), ((71/100),(1)), ((60931/500000),(108139/200000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨2,5,true,(256973/500000)⟩, ⟨3,13,true,(61571/500000)⟩,
   ⟨4,4,false,(229813/500000)⟩, ⟨5,2,false,(878763/1000000)⟩,
   ⟨6,3,false,(109793/125000)⟩, ⟨7,13,false,(52959/100000)⟩,
   ⟨8,5,false,(114467/125000)⟩, ⟨9,9,false,(283457/500000)⟩]

def state3 : Box := [((61571/500000),(257537/1000000)), ((12633/100000),(118369/250000)), ((48463/100000),(878763/1000000)), ((42579/100000),(109793/125000)), ((12633/100000),(229813/500000)), ((256973/500000),(114467/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((280741/1000000),(66649/100000)), ((149557/500000),(283457/500000)), ((213363/500000),(907/1000)), ((142073/250000),(88031/100000)), ((71/100),(1)), ((61571/500000),(52959/100000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨10,1,true,(132809/1000000)⟩, ⟨11,11,false,(431429/500000)⟩,
   ⟨12,8,true,(283043/1000000)⟩, ⟨13,9,true,(75451/250000)⟩,
   ⟨14,8,false,(329633/500000)⟩, ⟨15,10,true,(27161/62500)⟩,
   ⟨19,10,false,(896663/1000000)⟩, ⟨16,11,true,(71629/125000)⟩]

def state4 : Box := [((61571/500000),(257537/1000000)), ((132809/1000000),(118369/250000)), ((48463/100000),(878763/1000000)), ((42579/100000),(109793/125000)), ((12633/100000),(229813/500000)), ((256973/500000),(114467/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283043/1000000),(329633/500000)), ((75451/250000),(283457/500000)), ((27161/62500),(896663/1000000)), ((71629/125000),(431429/500000)), ((71/100),(1)), ((61571/500000),(52959/100000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨17,1,false,(229813/500000)⟩, ⟨17,4,true,(132809/1000000)⟩,
   ⟨18,3,true,(428971/1000000)⟩, ⟨20,11,true,(146507/250000)⟩,
   ⟨0,0,true,(1948/15625)⟩, ⟨0,2,true,(246961/500000)⟩,
   ⟨1,0,false,(255793/1000000)⟩, ⟨2,5,true,(128869/250000)⟩]

def state5 : Box := [((1948/15625),(255793/1000000)), ((132809/1000000),(229813/500000)), ((246961/500000),(878763/1000000)), ((428971/1000000),(109793/125000)), ((132809/1000000),(229813/500000)), ((128869/250000),(114467/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283043/1000000),(329633/500000)), ((75451/250000),(283457/500000)), ((27161/62500),(896663/1000000)), ((146507/250000),(431429/500000)), ((71/100),(1)), ((61571/500000),(52959/100000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨3,13,true,(1948/15625)⟩, ⟨4,4,false,(44853/100000)⟩,
   ⟨5,2,false,(175321/200000)⟩, ⟨6,3,false,(869921/1000000)⟩,
   ⟨7,13,false,(260689/500000)⟩, ⟨8,5,false,(903291/1000000)⟩,
   ⟨9,9,false,(112561/200000)⟩, ⟨10,1,true,(71603/500000)⟩]

def state6 : Box := [((1948/15625),(255793/1000000)), ((71603/500000),(229813/500000)), ((246961/500000),(175321/200000)), ((428971/1000000),(869921/1000000)), ((132809/1000000),(44853/100000)), ((128869/250000),(903291/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283043/1000000),(329633/500000)), ((75451/250000),(112561/200000)), ((27161/62500),(896663/1000000)), ((146507/250000),(431429/500000)), ((71/100),(1)), ((1948/15625),(260689/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨11,11,false,(847493/1000000)⟩, ⟨12,8,true,(35627/125000)⟩,
   ⟨13,9,true,(152201/500000)⟩, ⟨14,8,false,(653299/1000000)⟩,
   ⟨15,10,true,(55219/125000)⟩, ⟨19,10,false,(884181/1000000)⟩,
   ⟨17,1,false,(44853/100000)⟩, ⟨17,4,true,(71603/500000)⟩]

def state7 : Box := [((1948/15625),(255793/1000000)), ((71603/500000),(44853/100000)), ((246961/500000),(175321/200000)), ((428971/1000000),(869921/1000000)), ((71603/500000),(44853/100000)), ((128869/250000),(903291/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35627/125000),(653299/1000000)), ((152201/500000),(112561/200000)), ((55219/125000),(884181/1000000)), ((146507/250000),(847493/1000000)), ((71/100),(1)), ((1948/15625),(260689/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨18,3,true,(6784/15625)⟩]

def state8 : Box := [((1948/15625),(255793/1000000)), ((71603/500000),(44853/100000)), ((246961/500000),(175321/200000)), ((6784/15625),(869921/1000000)), ((71603/500000),(44853/100000)), ((128869/250000),(903291/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35627/125000),(653299/1000000)), ((152201/500000),(112561/200000)), ((55219/125000),(884181/1000000)), ((146507/250000),(847493/1000000)), ((71/100),(1)), ((1948/15625),(260689/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state8.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  have h7 := refineBox_sound h6 hf cuts7_checked
  exact refineBox_sound h7 hf cuts8_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage1.Coordinates
