module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Areas

/-! The coordinate refinements of stage 47 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Coordinates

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

def initial : Box := [((129759/1000000),(97357/250000)),
    ((6719/62500),(332169/1000000)),
    ((122221/200000),(82421/100000)),
    ((52101/125000),(329399/500000)),
    ((6719/62500),(185443/500000)),
    ((11026/15625),(248709/250000)),
    ((323711/1000000),(93839/200000)),
    ((315677/1000000),(491279/1000000)),
    ((207213/250000),(1)),
    ((811/6250),(419659/1000000)),
    ((400177/500000),(1)),
    ((75801/100000),(1)),
    ((213219/500000),(76483/100000)),
    ((26987/40000),(447899/500000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage46Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13857/20000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor13 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-60353/200000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage46Areas.bound1400 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1304851/1000000),[]),
    ((-1),[3,10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage46Areas.bound1497 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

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
    factor15]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(811/6250)⟩,
    ⟨1,1,true,(21501/200000)⟩,
    ⟨2,0,false,(38941/100000)⟩,
    ⟨2,7,true,(1973/6250)⟩,
    ⟨3,4,true,(21501/200000)⟩,
    ⟨5,10,true,(160071/200000)⟩,
    ⟨6,1,false,(6643/20000)⟩,
    ⟨6,6,true,(64743/200000)⟩]

def state0 : Box := [((811/6250),(38941/100000)),
    ((21501/200000),(6643/20000)),
    ((122221/200000),(82421/100000)),
    ((52101/125000),(329399/500000)),
    ((21501/200000),(185443/500000)),
    ((11026/15625),(248709/250000)),
    ((64743/200000),(93839/200000)),
    ((1973/6250),(491279/1000000)),
    ((207213/250000),(1)),
    ((811/6250),(419659/1000000)),
    ((160071/200000),(1)),
    ((75801/100000),(1)),
    ((213219/500000),(76483/100000)),
    ((26987/40000),(447899/500000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(828869/1000000)⟩,
    ⟨8,2,true,(152779/250000)⟩,
    ⟨8,5,true,(352837/500000)⟩,
    ⟨8,6,false,(469191/1000000)⟩,
    ⟨8,7,false,(491271/1000000)⟩,
    ⟨9,12,true,(426439/1000000)⟩,
    ⟨9,13,true,(674679/1000000)⟩,
    ⟨12,3,true,(416809/1000000)⟩]

def state1 : Box := [((811/6250),(38941/100000)),
    ((21501/200000),(6643/20000)),
    ((152779/250000),(82421/100000)),
    ((416809/1000000),(329399/500000)),
    ((21501/200000),(185443/500000)),
    ((352837/500000),(248709/250000)),
    ((64743/200000),(469191/1000000)),
    ((1973/6250),(491271/1000000)),
    ((828869/1000000),(1)),
    ((811/6250),(419659/1000000)),
    ((160071/200000),(1)),
    ((75801/100000),(1)),
    ((426439/1000000),(76483/100000)),
    ((674679/1000000),(447899/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,9,false,(419653/1000000)⟩,
    ⟨14,12,false,(764133/1000000)⟩,
    ⟨15,3,false,(658429/1000000)⟩,
    ⟨15,11,true,(37919/50000)⟩,
    ⟨2,0,false,(194699/500000)⟩,
    ⟨2,7,true,(157841/500000)⟩,
    ⟨5,4,false,(370757/1000000)⟩,
    ⟨6,1,false,(332143/1000000)⟩]

def state2 : Box := [((811/6250),(194699/500000)),
    ((21501/200000),(332143/1000000)),
    ((152779/250000),(82421/100000)),
    ((416809/1000000),(658429/1000000)),
    ((21501/200000),(370757/1000000)),
    ((352837/500000),(248709/250000)),
    ((64743/200000),(469191/1000000)),
    ((157841/500000),(491271/1000000)),
    ((828869/1000000),(1)),
    ((811/6250),(419653/1000000)),
    ((160071/200000),(1)),
    ((37919/50000),(1)),
    ((426439/1000000),(764133/1000000)),
    ((674679/1000000),(447899/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨6,6,true,(80929/250000)⟩,
    ⟨7,2,false,(824087/1000000)⟩,
    ⟨7,8,true,(829/1000)⟩,
    ⟨7,9,false,(104821/250000)⟩,
    ⟨8,2,true,(611119/1000000)⟩,
    ⟨8,5,true,(28231/40000)⟩,
    ⟨8,6,false,(93821/200000)⟩,
    ⟨8,7,false,(98239/200000)⟩]

def state3 : Box := [((811/6250),(194699/500000)),
    ((21501/200000),(332143/1000000)),
    ((611119/1000000),(824087/1000000)),
    ((416809/1000000),(658429/1000000)),
    ((21501/200000),(370757/1000000)),
    ((28231/40000),(248709/250000)),
    ((80929/250000),(93821/200000)),
    ((157841/500000),(98239/200000)),
    ((829/1000),(1)),
    ((811/6250),(104821/250000)),
    ((160071/200000),(1)),
    ((37919/50000),(1)),
    ((426439/1000000),(764133/1000000)),
    ((674679/1000000),(447899/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,13,true,(135027/200000)⟩,
    ⟨10,5,false,(994569/1000000)⟩,
    ⟨13,9,false,(209641/500000)⟩,
    ⟨14,12,false,(763813/1000000)⟩,
    ⟨0,0,true,(64891/500000)⟩,
    ⟨1,1,true,(5377/50000)⟩,
    ⟨2,0,false,(194643/500000)⟩,
    ⟨2,7,true,(315697/1000000)⟩]

def state4 : Box := [((64891/500000),(194643/500000)),
    ((5377/50000),(332143/1000000)),
    ((611119/1000000),(824087/1000000)),
    ((416809/1000000),(658429/1000000)),
    ((21501/200000),(370757/1000000)),
    ((28231/40000),(994569/1000000)),
    ((80929/250000),(93821/200000)),
    ((315697/1000000),(98239/200000)),
    ((829/1000),(1)),
    ((811/6250),(209641/500000)),
    ((160071/200000),(1)),
    ((37919/50000),(1)),
    ((426439/1000000),(763813/1000000)),
    ((135027/200000),(447899/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨3,4,true,(5377/50000)⟩,
    ⟨4,9,true,(129789/1000000)⟩,
    ⟨5,4,false,(185373/500000)⟩,
    ⟨5,10,true,(80039/100000)⟩,
    ⟨6,1,false,(41501/125000)⟩,
    ⟨6,6,true,(10117/31250)⟩,
    ⟨7,2,false,(824077/1000000)⟩,
    ⟨7,8,true,(41451/50000)⟩]

def state5 : Box := [((64891/500000),(194643/500000)),
    ((5377/50000),(41501/125000)),
    ((611119/1000000),(824077/1000000)),
    ((416809/1000000),(658429/1000000)),
    ((5377/50000),(185373/500000)),
    ((28231/40000),(994569/1000000)),
    ((10117/31250),(93821/200000)),
    ((315697/1000000),(98239/200000)),
    ((41451/50000),(1)),
    ((129789/1000000),(209641/500000)),
    ((80039/100000),(1)),
    ((37919/50000),(1)),
    ((426439/1000000),(763813/1000000)),
    ((135027/200000),(447899/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨8,2,true,(611287/1000000)⟩,
    ⟨8,5,true,(705847/1000000)⟩,
    ⟨8,6,false,(46899/100000)⟩,
    ⟨8,7,false,(490993/1000000)⟩,
    ⟨9,12,true,(106617/250000)⟩,
    ⟨9,13,true,(135071/200000)⟩,
    ⟨10,5,false,(198913/200000)⟩,
    ⟨11,13,false,(447897/500000)⟩]

def state6 : Box := [((64891/500000),(194643/500000)),
    ((5377/50000),(41501/125000)),
    ((611287/1000000),(824077/1000000)),
    ((416809/1000000),(658429/1000000)),
    ((5377/50000),(185373/500000)),
    ((705847/1000000),(198913/200000)),
    ((10117/31250),(46899/100000)),
    ((315697/1000000),(490993/1000000)),
    ((41451/50000),(1)),
    ((129789/1000000),(209641/500000)),
    ((80039/100000),(1)),
    ((37919/50000),(1)),
    ((106617/250000),(763813/1000000)),
    ((135071/200000),(447897/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨12,3,true,(16673/40000)⟩,
    ⟨13,9,false,(209589/500000)⟩,
    ⟨14,12,false,(381901/500000)⟩,
    ⟨15,3,false,(131683/200000)⟩,
    ⟨15,11,true,(75841/100000)⟩,
    ⟨0,0,true,(12979/100000)⟩,
    ⟨1,1,true,(53771/500000)⟩,
    ⟨2,0,false,(194489/500000)⟩]

def state7 : Box := [((12979/100000),(194489/500000)),
    ((53771/500000),(41501/125000)),
    ((611287/1000000),(824077/1000000)),
    ((16673/40000),(131683/200000)),
    ((5377/50000),(185373/500000)),
    ((705847/1000000),(198913/200000)),
    ((10117/31250),(46899/100000)),
    ((315697/1000000),(490993/1000000)),
    ((41451/50000),(1)),
    ((129789/1000000),(209589/500000)),
    ((80039/100000),(1)),
    ((75841/100000),(1)),
    ((106617/250000),(381901/500000)),
    ((135071/200000),(447897/500000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨2,7,true,(63143/200000)⟩,
    ⟨3,4,true,(53771/500000)⟩,
    ⟨4,9,true,(129791/1000000)⟩,
    ⟨5,4,false,(74147/200000)⟩,
    ⟨5,10,true,(100049/125000)⟩,
    ⟨6,1,false,(331811/1000000)⟩,
    ⟨6,6,true,(323763/1000000)⟩,
    ⟨7,2,false,(103009/125000)⟩]

def state8 : Box := [((12979/100000),(194489/500000)),
    ((53771/500000),(331811/1000000)),
    ((611287/1000000),(103009/125000)),
    ((16673/40000),(131683/200000)),
    ((53771/500000),(74147/200000)),
    ((705847/1000000),(198913/200000)),
    ((323763/1000000),(46899/100000)),
    ((63143/200000),(490993/1000000)),
    ((41451/50000),(1)),
    ((129791/1000000),(209589/500000)),
    ((100049/125000),(1)),
    ((75841/100000),(1)),
    ((106617/250000),(381901/500000)),
    ((135071/200000),(447897/500000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨7,8,true,(20729/25000)⟩,
    ⟨7,9,false,(104791/250000)⟩,
    ⟨8,2,true,(152833/250000)⟩,
    ⟨8,5,true,(705907/1000000)⟩,
    ⟨8,6,false,(468971/1000000)⟩,
    ⟨8,7,false,(98193/200000)⟩,
    ⟨9,12,true,(106621/250000)⟩,
    ⟨9,13,true,(337687/500000)⟩]

def state9 : Box := [((12979/100000),(194489/500000)),
    ((53771/500000),(331811/1000000)),
    ((152833/250000),(103009/125000)),
    ((16673/40000),(131683/200000)),
    ((53771/500000),(74147/200000)),
    ((705907/1000000),(198913/200000)),
    ((323763/1000000),(468971/1000000)),
    ((63143/200000),(98193/200000)),
    ((20729/25000),(1)),
    ((129791/1000000),(104791/250000)),
    ((100049/125000),(1)),
    ((75841/100000),(1)),
    ((106621/250000),(381901/500000)),
    ((337687/500000),(447897/500000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨10,5,false,(994543/1000000)⟩,
    ⟨12,3,true,(208413/500000)⟩,
    ⟨13,9,false,(419137/1000000)⟩,
    ⟨14,12,false,(30551/40000)⟩,
    ⟨15,11,true,(758411/1000000)⟩,
    ⟨0,0,true,(2028/15625)⟩,
    ⟨1,1,true,(21509/200000)⟩,
    ⟨2,0,false,(77787/200000)⟩]

def state10 : Box := [((2028/15625),(77787/200000)),
    ((21509/200000),(331811/1000000)),
    ((152833/250000),(103009/125000)),
    ((208413/500000),(131683/200000)),
    ((53771/500000),(74147/200000)),
    ((705907/1000000),(994543/1000000)),
    ((323763/1000000),(468971/1000000)),
    ((63143/200000),(98193/200000)),
    ((20729/25000),(1)),
    ((129791/1000000),(419137/1000000)),
    ((100049/125000),(1)),
    ((758411/1000000),(1)),
    ((106621/250000),(30551/40000)),
    ((337687/500000),(447897/500000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨2,7,true,(157861/500000)⟩,
    ⟨3,4,true,(21509/200000)⟩,
    ⟨4,9,true,(2028/15625)⟩,
    ⟨5,4,false,(185367/500000)⟩,
    ⟨5,10,true,(160079/200000)⟩,
    ⟨6,1,false,(331771/1000000)⟩,
    ⟨6,6,true,(323773/1000000)⟩,
    ⟨7,8,true,(829197/1000000)⟩]

def state11 : Box := [((2028/15625),(77787/200000)),
    ((21509/200000),(331771/1000000)),
    ((152833/250000),(103009/125000)),
    ((208413/500000),(131683/200000)),
    ((21509/200000),(185367/500000)),
    ((705907/1000000),(994543/1000000)),
    ((323773/1000000),(468971/1000000)),
    ((157861/500000),(98193/200000)),
    ((829197/1000000),(1)),
    ((2028/15625),(419137/1000000)),
    ((160079/200000),(1)),
    ((758411/1000000),(1)),
    ((106621/250000),(30551/40000)),
    ((337687/500000),(447897/500000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨8,2,true,(611363/1000000)⟩,
    ⟨8,5,true,(705933/1000000)⟩,
    ⟨8,6,false,(468957/1000000)⟩,
    ⟨8,7,false,(490939/1000000)⟩,
    ⟨9,12,true,(426487/1000000)⟩,
    ⟨9,13,true,(675393/1000000)⟩,
    ⟨10,5,false,(497271/500000)⟩,
    ⟨12,3,true,(416827/1000000)⟩]

def state12 : Box := [((2028/15625),(77787/200000)),
    ((21509/200000),(331771/1000000)),
    ((611363/1000000),(103009/125000)),
    ((416827/1000000),(131683/200000)),
    ((21509/200000),(185367/500000)),
    ((705933/1000000),(497271/500000)),
    ((323773/1000000),(468957/1000000)),
    ((157861/500000),(490939/1000000)),
    ((829197/1000000),(1)),
    ((2028/15625),(419137/1000000)),
    ((160079/200000),(1)),
    ((758411/1000000),(1)),
    ((426487/1000000),(30551/40000)),
    ((675393/1000000),(447897/500000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨13,9,false,(209559/500000)⟩,
    ⟨14,12,false,(381887/500000)⟩,
    ⟨15,3,false,(329207/500000)⟩,
    ⟨15,11,true,(758413/1000000)⟩,
    ⟨2,0,false,(12153/31250)⟩,
    ⟨2,7,true,(157863/500000)⟩,
    ⟨5,4,false,(370733/1000000)⟩,
    ⟨6,1,false,(82937/250000)⟩]

def state13 : Box := [((2028/15625),(12153/31250)),
    ((21509/200000),(82937/250000)),
    ((611363/1000000),(103009/125000)),
    ((416827/1000000),(329207/500000)),
    ((21509/200000),(370733/1000000)),
    ((705933/1000000),(497271/500000)),
    ((323773/1000000),(468957/1000000)),
    ((157863/500000),(490939/1000000)),
    ((829197/1000000),(1)),
    ((2028/15625),(209559/500000)),
    ((160079/200000),(1)),
    ((758413/1000000),(1)),
    ((426487/1000000),(381887/500000)),
    ((675393/1000000),(447897/500000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨6,6,true,(12951/40000)⟩,
    ⟨7,2,false,(824071/1000000)⟩,
    ⟨7,8,true,(414611/500000)⟩,
    ⟨7,9,false,(419117/1000000)⟩,
    ⟨8,2,true,(61137/100000)⟩,
    ⟨8,5,true,(705943/1000000)⟩,
    ⟨8,6,false,(468953/1000000)⟩,
    ⟨8,7,false,(61367/125000)⟩]

def state14 : Box := [((2028/15625),(12153/31250)),
    ((21509/200000),(82937/250000)),
    ((61137/100000),(824071/1000000)),
    ((416827/1000000),(329207/500000)),
    ((21509/200000),(370733/1000000)),
    ((705943/1000000),(497271/500000)),
    ((12951/40000),(468953/1000000)),
    ((157863/500000),(61367/125000)),
    ((414611/500000),(1)),
    ((2028/15625),(419117/1000000)),
    ((160079/200000),(1)),
    ((758413/1000000),(1)),
    ((426487/1000000),(381887/500000)),
    ((675393/1000000),(447897/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨9,12,true,(53311/125000)⟩,
    ⟨9,13,true,(135079/200000)⟩,
    ⟨10,5,false,(994541/1000000)⟩,
    ⟨13,9,false,(52389/125000)⟩,
    ⟨14,12,false,(190943/250000)⟩]

def state15 : Box := [((2028/15625),(12153/31250)),
    ((21509/200000),(82937/250000)),
    ((61137/100000),(824071/1000000)),
    ((416827/1000000),(329207/500000)),
    ((21509/200000),(370733/1000000)),
    ((705943/1000000),(994541/1000000)),
    ((12951/40000),(468953/1000000)),
    ((157863/500000),(61367/125000)),
    ((414611/500000),(1)),
    ((2028/15625),(52389/125000)),
    ((160079/200000),(1)),
    ((758413/1000000),(1)),
    ((53311/125000),(190943/250000)),
    ((135079/200000),(447897/500000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def final : Box := state15

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage46Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds final phys := by
  have hs := Context16.facts_hold S ht hgiven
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
  exact h16

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Coordinates
