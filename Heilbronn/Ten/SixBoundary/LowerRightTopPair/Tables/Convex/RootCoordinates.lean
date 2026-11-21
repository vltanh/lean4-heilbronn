module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context0

/-! The coordinate refinements of stage 0 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.RootCoordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((4875990/38657419),(5243/8963)),
    ((1037/10000),(477191/1310750)),
    ((135501/250000),(4409441/5243000)),
    ((3720/8963),(5243/8963)),
    ((1037/10000),(5243/8963)),
    ((135501/250000),(1)),
    ((3595139967/33781429000),(1960921/2621500)),
    ((4875990/38657419),(116632869500989553/148957218071189000)),
    ((918821493/1310750000),(1)),
    ((4875990/38657419),(391928507/1026254537)),
    ((13772581/52430000),(1)),
    ((4650/8963),(1)),
    ((13772581/52430000),(1)),
    ((4650/8963),(1))]

theorem initial_eq : coarseBox true false false false = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor16 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor17 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor18 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor19 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14,
    factor15,
    factor16,
    factor17,
    factor18,
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    factor13_nonneg S ht hbox hs,
    factor14_nonneg S ht hbox hs,
    factor15_nonneg S ht hbox hs,
    factor16_nonneg S ht hbox hs,
    factor17_nonneg S ht hbox hs,
    factor18_nonneg S ht hbox hs,
    factor19_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,1,true,(106423/1000000)⟩,
    ⟨2,4,true,(106423/1000000)⟩,
    ⟨4,7,true,(633/5000)⟩,
    ⟨5,9,true,(633/5000)⟩,
    ⟨6,10,true,(280491/1000000)⟩,
    ⟨7,2,false,(797103/1000000)⟩,
    ⟨7,8,true,(80011/100000)⟩,
    ⟨8,6,false,(338623/500000)⟩]

def state0 : Box := [((4875990/38657419),(5243/8963)),
    ((106423/1000000),(477191/1310750)),
    ((135501/250000),(797103/1000000)),
    ((3720/8963),(5243/8963)),
    ((106423/1000000),(5243/8963)),
    ((135501/250000),(1)),
    ((3595139967/33781429000),(338623/500000)),
    ((633/5000),(116632869500989553/148957218071189000)),
    ((80011/100000),(1)),
    ((633/5000),(391928507/1026254537)),
    ((280491/1000000),(1)),
    ((4650/8963),(1)),
    ((13772581/52430000),(1)),
    ((4650/8963),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨9,6,false,(60319/100000)⟩,
    ⟨9,7,false,(149963/200000)⟩,
    ⟨10,11,true,(103823/200000)⟩,
    ⟨11,12,true,(4147/15625)⟩,
    ⟨11,13,true,(103823/200000)⟩,
    ⟨13,11,true,(13541/25000)⟩,
    ⟨13,12,false,(445037/500000)⟩,
    ⟨16,5,true,(679967/1000000)⟩]

def state1 : Box := [((4875990/38657419),(5243/8963)),
    ((106423/1000000),(477191/1310750)),
    ((135501/250000),(797103/1000000)),
    ((3720/8963),(5243/8963)),
    ((106423/1000000),(5243/8963)),
    ((679967/1000000),(1)),
    ((3595139967/33781429000),(60319/100000)),
    ((633/5000),(149963/200000)),
    ((80011/100000),(1)),
    ((633/5000),(391928507/1026254537)),
    ((280491/1000000),(1)),
    ((13541/25000),(1)),
    ((4147/15625),(445037/500000)),
    ((103823/200000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨17,3,false,(36481/62500)⟩,
    ⟨17,4,false,(18203/50000)⟩,
    ⟨18,1,false,(181341/500000)⟩,
    ⟨18,3,true,(26019/62500)⟩,
    ⟨19,2,false,(398271/500000)⟩,
    ⟨19,9,false,(190319/500000)⟩,
    ⟨0,0,true,(134759/1000000)⟩,
    ⟨1,1,true,(26871/250000)⟩]

def state2 : Box := [((134759/1000000),(5243/8963)),
    ((26871/250000),(181341/500000)),
    ((135501/250000),(398271/500000)),
    ((26019/62500),(36481/62500)),
    ((106423/1000000),(18203/50000)),
    ((679967/1000000),(1)),
    ((3595139967/33781429000),(60319/100000)),
    ((633/5000),(149963/200000)),
    ((80011/100000),(1)),
    ((633/5000),(190319/500000)),
    ((280491/1000000),(1)),
    ((13541/25000),(1)),
    ((4147/15625),(445037/500000)),
    ((103823/200000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨2,4,true,(26871/250000)⟩,
    ⟨3,6,true,(26871/250000)⟩,
    ⟨4,7,true,(67483/500000)⟩,
    ⟨5,9,true,(67483/500000)⟩,
    ⟨6,10,true,(286021/1000000)⟩,
    ⟨7,2,false,(792749/1000000)⟩,
    ⟨7,8,true,(403617/500000)⟩,
    ⟨9,6,false,(118551/200000)⟩]

def state3 : Box := [((134759/1000000),(5243/8963)),
    ((26871/250000),(181341/500000)),
    ((135501/250000),(792749/1000000)),
    ((26019/62500),(36481/62500)),
    ((26871/250000),(18203/50000)),
    ((679967/1000000),(1)),
    ((26871/250000),(118551/200000)),
    ((67483/500000),(149963/200000)),
    ((403617/500000),(1)),
    ((67483/500000),(190319/500000)),
    ((286021/1000000),(1)),
    ((13541/25000),(1)),
    ((4147/15625),(445037/500000)),
    ((103823/200000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,7,false,(747103/1000000)⟩,
    ⟨11,12,true,(266813/1000000)⟩,
    ⟨11,13,true,(296197/500000)⟩,
    ⟨13,11,true,(543147/1000000)⟩,
    ⟨13,12,false,(840671/1000000)⟩,
    ⟨14,11,false,(873157/1000000)⟩,
    ⟨14,12,true,(6221/20000)⟩,
    ⟨15,0,false,(36481/62500)⟩]

def state4 : Box := [((134759/1000000),(36481/62500)),
    ((26871/250000),(181341/500000)),
    ((135501/250000),(792749/1000000)),
    ((26019/62500),(36481/62500)),
    ((26871/250000),(18203/50000)),
    ((679967/1000000),(1)),
    ((26871/250000),(118551/200000)),
    ((67483/500000),(747103/1000000)),
    ((403617/500000),(1)),
    ((67483/500000),(190319/500000)),
    ((286021/1000000),(1)),
    ((543147/1000000),(873157/1000000)),
    ((6221/20000),(840671/1000000)),
    ((296197/500000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨16,5,true,(683701/1000000)⟩,
    ⟨17,3,false,(583201/1000000)⟩,
    ⟨17,4,false,(181341/500000)⟩,
    ⟨18,1,false,(181071/500000)⟩,
    ⟨18,3,true,(416799/1000000)⟩,
    ⟨19,2,false,(19813/25000)⟩,
    ⟨19,9,false,(380143/1000000)⟩,
    ⟨0,0,true,(135759/1000000)⟩]

def state5 : Box := [((135759/1000000),(36481/62500)),
    ((26871/250000),(181071/500000)),
    ((135501/250000),(19813/25000)),
    ((416799/1000000),(583201/1000000)),
    ((26871/250000),(181341/500000)),
    ((683701/1000000),(1)),
    ((26871/250000),(118551/200000)),
    ((67483/500000),(747103/1000000)),
    ((403617/500000),(1)),
    ((67483/500000),(380143/1000000)),
    ((286021/1000000),(1)),
    ((543147/1000000),(873157/1000000)),
    ((6221/20000),(840671/1000000)),
    ((296197/500000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨1,1,true,(13451/125000)⟩,
    ⟨2,4,true,(13451/125000)⟩,
    ⟨3,6,true,(13451/125000)⟩,
    ⟨4,7,true,(135783/1000000)⟩,
    ⟨5,9,true,(135783/1000000)⟩,
    ⟨6,10,true,(155553/500000)⟩,
    ⟨7,2,false,(792141/1000000)⟩,
    ⟨7,8,true,(808101/1000000)⟩]

def state6 : Box := [((135759/1000000),(36481/62500)),
    ((13451/125000),(181071/500000)),
    ((135501/250000),(792141/1000000)),
    ((416799/1000000),(583201/1000000)),
    ((13451/125000),(181341/500000)),
    ((683701/1000000),(1)),
    ((13451/125000),(118551/200000)),
    ((135783/1000000),(747103/1000000)),
    ((808101/1000000),(1)),
    ((135783/1000000),(380143/1000000)),
    ((155553/500000),(1)),
    ((543147/1000000),(873157/1000000)),
    ((6221/20000),(840671/1000000)),
    ((296197/500000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨9,6,false,(295791/500000)⟩,
    ⟨9,7,false,(746753/1000000)⟩,
    ⟨10,10,true,(461163/1000000)⟩,
    ⟨11,13,true,(312569/500000)⟩,
    ⟨12,10,false,(490347/500000)⟩,
    ⟨13,11,true,(4461/8000)⟩,
    ⟨13,12,false,(787399/1000000)⟩,
    ⟨14,11,false,(431597/500000)⟩]

def state7 : Box := [((135759/1000000),(36481/62500)),
    ((13451/125000),(181071/500000)),
    ((135501/250000),(792141/1000000)),
    ((416799/1000000),(583201/1000000)),
    ((13451/125000),(181341/500000)),
    ((683701/1000000),(1)),
    ((13451/125000),(295791/500000)),
    ((135783/1000000),(746753/1000000)),
    ((808101/1000000),(1)),
    ((135783/1000000),(380143/1000000)),
    ((461163/1000000),(490347/500000)),
    ((4461/8000),(431597/500000)),
    ((6221/20000),(787399/1000000)),
    ((312569/500000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,12,true,(79459/250000)⟩,
    ⟨15,0,false,(583201/1000000)⟩,
    ⟨16,5,true,(342113/500000)⟩,
    ⟨17,3,false,(583143/1000000)⟩,
    ⟨17,4,false,(181071/500000)⟩,
    ⟨18,1,false,(181039/500000)⟩,
    ⟨18,3,true,(416857/1000000)⟩,
    ⟨19,2,false,(396057/500000)⟩]

def state8 : Box := [((135759/1000000),(583201/1000000)),
    ((13451/125000),(181039/500000)),
    ((135501/250000),(396057/500000)),
    ((416857/1000000),(583143/1000000)),
    ((13451/125000),(181071/500000)),
    ((342113/500000),(1)),
    ((13451/125000),(295791/500000)),
    ((135783/1000000),(746753/1000000)),
    ((808101/1000000),(1)),
    ((135783/1000000),(380143/1000000)),
    ((461163/1000000),(490347/500000)),
    ((4461/8000),(431597/500000)),
    ((79459/250000),(787399/1000000)),
    ((312569/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨19,9,false,(76017/200000)⟩,
    ⟨0,0,true,(16983/125000)⟩,
    ⟨1,1,true,(107621/1000000)⟩,
    ⟨2,4,true,(107621/1000000)⟩,
    ⟨3,6,true,(107621/1000000)⟩,
    ⟨4,7,true,(67933/500000)⟩,
    ⟨5,9,true,(67933/500000)⟩,
    ⟨7,2,false,(198019/250000)⟩]

def state9 : Box := [((16983/125000),(583201/1000000)),
    ((107621/1000000),(181039/500000)),
    ((135501/250000),(198019/250000)),
    ((416857/1000000),(583143/1000000)),
    ((107621/1000000),(181071/500000)),
    ((342113/500000),(1)),
    ((107621/1000000),(295791/500000)),
    ((67933/500000),(746753/1000000)),
    ((808101/1000000),(1)),
    ((67933/500000),(76017/200000)),
    ((461163/1000000),(490347/500000)),
    ((4461/8000),(431597/500000)),
    ((79459/250000),(787399/1000000)),
    ((312569/500000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨7,8,true,(12628/15625)⟩,
    ⟨9,6,false,(29573/50000)⟩,
    ⟨9,7,false,(149343/200000)⟩,
    ⟨10,10,true,(238227/500000)⟩,
    ⟨11,13,true,(660001/1000000)⟩,
    ⟨12,10,false,(121713/125000)⟩,
    ⟨13,11,true,(1758/3125)⟩,
    ⟨13,12,false,(777313/1000000)⟩]

def state10 : Box := [((16983/125000),(583201/1000000)),
    ((107621/1000000),(181039/500000)),
    ((135501/250000),(198019/250000)),
    ((416857/1000000),(583143/1000000)),
    ((107621/1000000),(181071/500000)),
    ((342113/500000),(1)),
    ((107621/1000000),(29573/50000)),
    ((67933/500000),(149343/200000)),
    ((12628/15625),(1)),
    ((67933/500000),(76017/200000)),
    ((238227/500000),(121713/125000)),
    ((1758/3125),(431597/500000)),
    ((79459/250000),(777313/1000000)),
    ((660001/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨14,11,false,(861131/1000000)⟩,
    ⟨14,12,true,(320221/1000000)⟩,
    ⟨15,0,false,(583143/1000000)⟩,
    ⟨16,5,true,(342141/500000)⟩,
    ⟨17,3,false,(583137/1000000)⟩,
    ⟨17,4,false,(181039/500000)⟩,
    ⟨18,1,false,(45259/125000)⟩,
    ⟨18,3,true,(416863/1000000)⟩]

def state11 : Box := [((16983/125000),(583143/1000000)),
    ((107621/1000000),(45259/125000)),
    ((135501/250000),(198019/250000)),
    ((416863/1000000),(583137/1000000)),
    ((107621/1000000),(181039/500000)),
    ((342141/500000),(1)),
    ((107621/1000000),(29573/50000)),
    ((67933/500000),(149343/200000)),
    ((12628/15625),(1)),
    ((67933/500000),(76017/200000)),
    ((238227/500000),(121713/125000)),
    ((1758/3125),(861131/1000000)),
    ((320221/1000000),(777313/1000000)),
    ((660001/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨19,2,false,(792073/1000000)⟩,
    ⟨19,9,false,(380079/1000000)⟩,
    ⟨0,0,true,(1087/8000)⟩,
    ⟨1,1,true,(107623/1000000)⟩,
    ⟨2,4,true,(107623/1000000)⟩,
    ⟨3,6,true,(107623/1000000)⟩,
    ⟨4,7,true,(1087/8000)⟩,
    ⟨5,9,true,(1087/8000)⟩]

def state12 : Box := [((1087/8000),(583143/1000000)),
    ((107623/1000000),(45259/125000)),
    ((135501/250000),(792073/1000000)),
    ((416863/1000000),(583137/1000000)),
    ((107623/1000000),(181039/500000)),
    ((342141/500000),(1)),
    ((107623/1000000),(29573/50000)),
    ((1087/8000),(149343/200000)),
    ((12628/15625),(1)),
    ((1087/8000),(380079/1000000)),
    ((238227/500000),(121713/125000)),
    ((1758/3125),(861131/1000000)),
    ((320221/1000000),(777313/1000000)),
    ((660001/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨7,2,false,(792069/1000000)⟩,
    ⟨7,8,true,(404101/500000)⟩,
    ⟨9,6,false,(591447/1000000)⟩,
    ⟨9,7,false,(746711/1000000)⟩,
    ⟨10,10,true,(479617/1000000)⟩,
    ⟨11,13,true,(666597/1000000)⟩,
    ⟨12,10,false,(243069/250000)⟩,
    ⟨13,11,true,(563857/1000000)⟩]

def state13 : Box := [((1087/8000),(583143/1000000)),
    ((107623/1000000),(45259/125000)),
    ((135501/250000),(792069/1000000)),
    ((416863/1000000),(583137/1000000)),
    ((107623/1000000),(181039/500000)),
    ((342141/500000),(1)),
    ((107623/1000000),(591447/1000000)),
    ((1087/8000),(746711/1000000)),
    ((404101/500000),(1)),
    ((1087/8000),(380079/1000000)),
    ((479617/1000000),(243069/250000)),
    ((563857/1000000),(861131/1000000)),
    ((320221/1000000),(777313/1000000)),
    ((666597/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨13,12,false,(775083/1000000)⟩,
    ⟨14,11,false,(430333/500000)⟩,
    ⟨14,12,true,(64171/200000)⟩,
    ⟨15,0,false,(583137/1000000)⟩,
    ⟨16,5,true,(10692/15625)⟩,
    ⟨17,3,false,(18223/31250)⟩,
    ⟨17,4,false,(45259/125000)⟩,
    ⟨18,1,false,(36207/100000)⟩]

def state14 : Box := [((1087/8000),(583137/1000000)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(792069/1000000)),
    ((416863/1000000),(18223/31250)),
    ((107623/1000000),(45259/125000)),
    ((10692/15625),(1)),
    ((107623/1000000),(591447/1000000)),
    ((1087/8000),(746711/1000000)),
    ((404101/500000),(1)),
    ((1087/8000),(380079/1000000)),
    ((479617/1000000),(243069/250000)),
    ((563857/1000000),(430333/500000)),
    ((64171/200000),(775083/1000000)),
    ((666597/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨18,3,true,(13027/31250)⟩,
    ⟨19,2,false,(198017/250000)⟩,
    ⟨19,9,false,(190039/500000)⟩,
    ⟨0,0,true,(33969/250000)⟩,
    ⟨4,7,true,(33969/250000)⟩,
    ⟨5,9,true,(33969/250000)⟩,
    ⟨7,8,true,(808203/1000000)⟩,
    ⟨9,6,false,(118289/200000)⟩]

def state15 : Box := [((33969/250000),(583137/1000000)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(45259/125000)),
    ((10692/15625),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(746711/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((479617/1000000),(243069/250000)),
    ((563857/1000000),(430333/500000)),
    ((64171/200000),(775083/1000000)),
    ((666597/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨9,7,false,(74671/100000)⟩,
    ⟨10,10,true,(480329/1000000)⟩,
    ⟨11,13,true,(133611/200000)⟩,
    ⟨12,10,false,(242989/250000)⟩,
    ⟨13,11,true,(564173/1000000)⟩,
    ⟨13,12,false,(30983/40000)⟩,
    ⟨14,11,false,(10757/12500)⟩,
    ⟨14,12,true,(32101/100000)⟩]

def state16 : Box := [((33969/250000),(583137/1000000)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(45259/125000)),
    ((10692/15625),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((480329/1000000),(242989/250000)),
    ((564173/1000000),(10757/12500)),
    ((32101/100000),(30983/40000)),
    ((133611/200000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨15,0,false,(18223/31250)⟩,
    ⟨16,5,true,(684289/1000000)⟩,
    ⟨17,4,false,(36207/100000)⟩]

def state17 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((480329/1000000),(242989/250000)),
    ((564173/1000000),(10757/12500)),
    ((32101/100000),(30983/40000)),
    ((133611/200000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def final : Box := state17

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context0.given) : Box.Holds initial phys := by
  have hs := Context0.facts_hold S ht hgiven
  have hstart := S.coarse_box true false false false ht (by intro h; cases h) (by intro h; cases h)
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context0.given) : Box.Holds final phys := by
  have hs := Context0.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  have h13 := refineBox_sound h12 hf refine12
  have h14 := refineBox_sound h13 hf refine13
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  exact h18

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.RootCoordinates
