module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineTerminal
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows5

/-! Scalar interval contradictions and affine envelope certificates. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def affinermmmmmmppmppmpp : AffineTerminal where
  factors := [.relation (.affine (1,2,3,4)) false,
    .relation (.affine (1,2,3,8)) true,
    .relation (.affine (1,2,3,9)) true,
    .relation (.affine (1,2,8,9)) true,
    .relation (.affine (1,3,4,9)) false,
    .relation (.affine (2,3,8,9)) false,
    .relation (.affine (2,4,8,9)) false,
    .relation (.anchorQuad false) true,
    .envelope (.six 8 9 1 2 3 4) true [⟨(-1),20,60⟩,⟨(-1),701,681⟩,⟨(1),126,699⟩,⟨(-1),700,691⟩],
    .envelope (.six 1 3 2 4 8 9) true [⟨(-1),688,680⟩,⟨(-1),60,20⟩,⟨(1),699,126⟩,⟨(-1),689,684⟩],
    .envelope (.six 2 8 1 3 4 9) true [⟨(1),126,699⟩,⟨(-1),46,683⟩,⟨(-1),29,38⟩,⟨(-1),680,688⟩],
    .envelope (.plucker ⟨4,2,3,8,9⟩) true [⟨(1),84,46⟩,⟨(-1),701,60⟩,⟨(-1),689,45⟩]]
  weights := [7,18,19,19,1,19,16,15,65,100,13,7]
  sum := [((1789212755131/125000000000),[]),((49477/200000),[234]),((-69/200),[123]),((48037/100000),[124]),((11978711/250000),[134]),((-38209/1000),[238]),((-209/1000),[128]),((219/5000),[138]),((-38),[129]),((-145253/500000),[139]),((117/250),[289]),((-101/800),[189]),((-107381/1000000),[349]),((-4627/1000),[149]),((-56437/200000),[389]),((108253/500000),[248]),((-2491/2500),[249]),((-530279/4000),[489]),((-628467/500000),[348])]
  box := [701,81,20,72,700,702,698,126,38,82,683,75,684,169,24,76,680,77,699,87,681,697,46,685,29,79,691,89,688,84,689,85,60,696,45,88]

theorem affinermmmmmmppmppmpp_checked : affinermmmmmmppmppmpp.check tablermmmmmmppmppmpp stagermmmmmmppmppmpp.records = true := by decide +kernel

theorem intervalrmmmmmmppmpppm_checked : (LowerCentralSidePair.ScalarEnd.interval 795 794).check [] stagermmmmmmppmpppm.records = true := by decide +kernel

def affinermmmmmmppmppppm : AffineTerminal where
  factors := [.relation (.fan (0,2,3) 5) true,
    .relation (.fan (0,3,4) 6) false,
    .relation (.fan (0,3,7) 5) false,
    .relation (.fan (1,2,3) 6) true,
    .relation (.fan (1,2,4) 6) true,
    .relation (.fan (1,2,5) 6) true,
    .relation (.fan (1,2,7) 6) true,
    .relation (.fan (2,3,6) 5) true,
    .relation (.fan (2,3,8) 5) true,
    .relation (.fan (2,4,7) 5) false,
    .relation (.fan (2,5,9) 6) true,
    .relation (.fan (2,7,9) 6) true,
    .relation (.fan (4,7,9) 5) false,
    .relation (.affine (0,1,2,3)) true,
    .relation (.affine (0,1,2,5)) true,
    .relation (.affine (0,1,2,6)) true,
    .relation (.affine (0,1,2,7)) true,
    .relation (.affine (0,1,2,8)) true,
    .relation (.affine (0,1,3,9)) false,
    .relation (.affine (0,1,4,6)) false,
    .relation (.affine (0,1,4,7)) true,
    .relation (.affine (0,1,5,7)) true,
    .relation (.affine (0,1,7,8)) true,
    .relation (.affine (0,2,3,6)) true,
    .relation (.affine (0,2,5,8)) true,
    .relation (.affine (0,3,5,8)) true,
    .relation (.affine (0,3,7,8)) false,
    .relation (.affine (0,5,7,9)) true,
    .relation (.affine (1,2,4,7)) true,
    .relation (.affine (1,2,4,8)) true,
    .relation (.affine (1,2,4,9)) true,
    .relation (.affine (1,2,7,8)) false,
    .relation (.affine (1,3,4,8)) true,
    .relation (.affine (1,3,4,9)) true,
    .relation (.affine (1,3,6,7)) false,
    .relation (.affine (1,3,7,8)) false,
    .relation (.affine (1,3,7,9)) false,
    .relation (.affine (1,3,8,9)) true,
    .relation (.affine (1,4,7,9)) false,
    .relation (.affine (1,6,7,9)) false,
    .relation (.affine (2,3,4,6)) true,
    .relation (.affine (2,3,4,9)) true,
    .relation (.affine (2,3,5,7)) false,
    .relation (.affine (2,3,7,8)) false,
    .relation (.affine (2,3,8,9)) true,
    .relation (.affine (2,4,5,9)) false,
    .relation (.affine (2,4,8,9)) false,
    .relation (.affine (3,4,8,9)) false,
    .relation (.affine (3,7,8,9)) false,
    .relation (.contact 1) true,
    .relation (.anchorQuad false) true,
    .relation (.anchorQuad true) true,
    .envelope (.six 7 9 0 2 3 5) true [⟨(-1),8,75⟩,⟨(-1),50,26⟩,⟨(-1),13,62⟩,⟨(1),9,145⟩],
    .envelope (.six 0 3 4 5 7 9) false [⟨(-1),70,17⟩,⟨(-1),75,12⟩,⟨(-1),72,13⟩,⟨(1),71,93⟩],
    .envelope (.plucker ⟨2,0,1,3,5⟩) true [⟨(1),27,87⟩,⟨(-1),50,0⟩,⟨(-1),29,8⟩],
    .envelope (.six 2 3 0 1 5 7) false [⟨(-1),3,52⟩,⟨(-1),43,8⟩,⟨(1),99,27⟩,⟨(-1),5,50⟩],
    .envelope (.six 7 9 2 3 5 6) false [⟨(-1),50,76⟩,⟨(-1),65,62⟩,⟨(1),58,145⟩,⟨(-1),51,75⟩],
    .envelope (.plucker ⟨9,0,1,3,4⟩) true [⟨(1),37,98⟩,⟨(-1),64,7⟩,⟨(-1),41,17⟩],
    .envelope (.six 0 3 2 6 7 9) false [⟨(1),60,95⟩,⟨(-1),76,8⟩,⟨(-1),62,14⟩,⟨(-1),61,15⟩],
    .envelope (.plucker ⟨3,1,2,4,8⟩) true [⟨(1),127,36⟩,⟨(-1),53,33⟩,⟨(-1),63,27⟩],
    .envelope (.plucker ⟨3,2,4,8,9⟩) false [⟨(1),127,69⟩,⟨(-1),53,64⟩,⟨(-1),54,63⟩],
    .envelope (.six 0 7 2 3 5 8) false [⟨(-1),50,25⟩,⟨(1),66,88⟩,⟨(-1),59,15⟩,⟨(1),53,99⟩],
    .envelope (.plucker ⟨1,0,2,4,9⟩) false [⟨(1),32,80⟩,⟨(-1),28,7⟩,⟨(-1),41,0⟩],
    .envelope (.plucker ⟨8,0,2,3,5⟩) false [⟨(-1),53,22⟩,⟨(1),59,94⟩,⟨(1),66,89⟩],
    .envelope (.plucker ⟨3,0,2,4,9⟩) false [⟨(1),54,90⟩,⟨(-1),127,95⟩,⟨(-1),64,8⟩],
    .envelope (.six 0 8 1 3 6 7) true [⟨(1),34,103⟩,⟨(-1),67,6⟩,⟨(-1),44,16⟩,⟨(-1),35,24⟩],
    .envelope (.six 1 6 0 4 7 9) true [⟨(-1),19,45⟩,⟨(-1),72,4⟩,⟨(1),104,38⟩,⟨(-1),20,44⟩],
    .envelope (.plucker ⟨9,0,1,4,7⟩) false [⟨(1),47,98⟩,⟨(-1),72,7⟩,⟨(-1),41,26⟩],
    .envelope (.plucker ⟨1,0,4,7,9⟩) true [⟨(1),47,80⟩,⟨(-1),39,7⟩,⟨(-1),41,5⟩],
    .envelope (.six 0 4 1 3 6 7) true [⟨(1),34,97⟩,⟨(-1),67,2⟩,⟨(-1),44,12⟩,⟨(-1),35,18⟩],
    .envelope (.six 1 6 0 5 7 9) true [⟨(-1),21,45⟩,⟨(-1),75,4⟩,⟨(1),104,42⟩,⟨(-1),23,44⟩],
    .envelope (.six 0 6 1 3 4 8) false [⟨(-1),33,24⟩,⟨(-1),63,4⟩,⟨(-1),40,14⟩,⟨(1),114,18⟩],
    .envelope (.six 5 6 1 2 3 9) false [⟨(1),105,74⟩,⟨(-1),54,42⟩,⟨(-1),37,58⟩,⟨(-1),32,65⟩],
    .envelope (.plucker ⟨7,0,2,4,9⟩) false [⟨(1),62,97⟩,⟨(-1),132,104⟩,⟨(-1),72,10⟩],
    .envelope (.six 0 5 1 2 3 9) true [⟨(1),27,101⟩,⟨(-1),54,3⟩,⟨(-1),37,9⟩,⟨(-1),32,13⟩],
    .envelope (.plucker ⟨4,1,2,8,9⟩) true [⟨(1),134,40⟩,⟨(-1),56,41⟩,⟨(-1),73,28⟩],
    .envelope (.six 2 3 1 7 8 9) true [⟨(1),124,54⟩,⟨(-1),77,27⟩,⟨(-1),48,52⟩,⟨(-1),47,53⟩],
    .envelope (.six 0 3 1 2 6 9) true [⟨(1),30,95⟩,⟨(-1),61,1⟩,⟨(-1),45,8⟩,⟨(-1),32,14⟩]]
  weights := [230,25,8,391,25,74,47,591,67,8,8,103,38,53,41,82,3,5,7,50,30,15,3,82,11,5,3,14,10,30,199,35,590,39,35,51,18,12,20,240,25,56,8,35,53,8,53,348,89,230,394,146,147,68,119,52,1000,44,157,833,798,29,386,57,91,29,76,32,427,343,82,33,10,19,31,882,128,645]
  sum := [((150143043037680253/401857200000000),[]),((-537857/500),[235]),((243/1000),[23]),((5668749491/6825600000),[25]),((-76467/250),[35]),((-69/1000),[34]),((143/1000),[36]),((27/1000),[46]),((13/500),[37]),((-447/1000),[57]),((-878087723/1296000000),[123]),((277/1600),[126]),((4839887/7536000),[136]),((19/250),[124]),((2477/20736),[146]),((1666087/4095360),[256]),((-201/1000),[125]),((113983/1036800),[156]),((17123/24000),[267]),((-1),[127]),((-227867/500),[167]),((-87093/100),[356]),((15313559/10368000),[238]),((-393667401/9812500),[258]),((-143/250),[358]),((-64685/82944),[247]),((-16243/250),[457]),((-167379/500),[269]),((4559/12500),[569]),((-787/24000),[279]),((197/1000),[679]),((-27/200),[479]),((721/1800),[459]),((-370611/1000),[579]),((-193/200),[12]),((3/200),[13]),((-7/20),[15]),((101/1000),[16]),((99/250),[27]),((453/1000),[17]),((-699/1000),[28]),((-91/1000),[18]),((949/4500),[139]),((11/500),[39]),((-246847/1000),[19]),((-11/125),[14]),((289/1000),[147]),((33/250),[47]),((123/250),[157]),((-21/125),[178]),((97/1000),[58]),((151/250),[38]),((23/200),[79]),((-14/125),[59]),((487/500),[248]),((-17629371/19750000),[148]),((13/500),[249]),((8377/12500),[129]),((-261/1000),[149]),((-196983/1000),[348]),((-119/250),[134]),((-807/1000),[138]),((877/1000),[349]),((101/250),[367]),((-149/250),[137]),((-329/1000),[379]),((-11906/28125),[179]),((-107/125),[389]),((12/125),[189]),((-13/40),[169]),((-16157/24000),[234]),((-184187/1125000),[239]),((147/250),[237]),((-323539/500),[489]),((21/125),[789]),((-279/25),[68])]
  box := [50,128,8,86,9,87,13,91,12,90,14,92,18,96,15,93,21,99,27,105,30,108,34,112,28,106,38,116,58,135,29,107,42,120,60,137,31,109,44,122,65,142,53,130,59,136,66,143,55,132,70,147,61,138,74,151,62,139,76,153,72,149,71,148,75,152,0,78,1,79,3,81,4,82,10,88,5,83,11,89,6,84,37,115,17,95,7,85,2,80,39,117,19,97,43,121,46,124,22,100,16,94,26,104,23,101,56,133,40,118,57,134,32,110,41,119,63,140,33,111,36,114,64,141,67,144,35,113,68,145,47,125,69,146,48,126,45,123,49,127,54,131,52,129,73,150,77,154,24,102]

theorem affinermmmmmmppmppppm_checked : affinermmmmmmppmppppm.check tablermmmmmmppmppppm stagermmmmmmppmppppm.records = true := by decide +kernel

theorem intervalrmmmmmmppmppppp_checked : (LowerCentralSidePair.ScalarEnd.interval 485 492).check [] stagermmmmmmppmppppp.records = true := by decide +kernel

def affinermmmmmmppp : AffineTerminal where
  factors := [.relation (.fan (0,1,7) 5) false,
    .relation (.fan (0,1,7) 6) false,
    .relation (.fan (0,2,3) 5) true,
    .relation (.fan (1,2,3) 6) true,
    .relation (.fan (1,2,5) 6) true,
    .relation (.fan (1,2,7) 6) true,
    .relation (.fan (1,6,7) 5) true,
    .relation (.fan (2,3,6) 5) true,
    .relation (.fan (3,6,7) 5) true,
    .relation (.affine (0,1,2,3)) true,
    .relation (.affine (0,1,2,5)) true,
    .relation (.affine (0,1,2,6)) true,
    .relation (.affine (0,1,2,7)) true,
    .relation (.affine (0,2,3,6)) true,
    .relation (.affine (0,2,3,7)) true,
    .relation (.affine (2,3,5,7)) false,
    .relation (.quad (0,2,3,6) [5] false) true,
    .relation (.contact 1) true,
    .envelope (.six 1 2 0 3 6 7) false [⟨(-1),10,17⟩,⟨(-1),32,0⟩,⟨(1),48,15⟩,⟨(-1),11,16⟩],
    .envelope (.six 0 3 1 5 6 7) true [⟨(1),19,45⟩,⟨(-1),33,1⟩,⟨(-1),21,9⟩,⟨(-1),20,10⟩],
    .envelope (.plucker ⟨7,0,1,2,5⟩) false [⟨(-1),28,4⟩,⟨(1),51,13⟩,⟨(1),20,42⟩],
    .envelope (.plucker ⟨2,0,4,5,7⟩) false [⟨(1),60,7⟩,⟨(-1),25,8⟩,⟨(-1),28,6⟩],
    .envelope (.six 5 7 0 1 3 6) false [⟨(-1),1,33⟩,⟨(1),52,13⟩,⟨(-1),10,20⟩,⟨(-1),3,31⟩],
    .envelope (.six 5 6 0 2 3 7) false [⟨(-1),5,33⟩,⟨(-1),24,12⟩,⟨(1),45,27⟩,⟨(-1),8,30⟩],
    .envelope (.six 3 6 0 1 5 7) true [⟨(-1),2,32⟩,⟨(-1),20,10⟩,⟨(1),13,52⟩,⟨(1),38,30⟩],
    .envelope (.six 0 3 1 2 6 7) true [⟨(-1),16,11⟩,⟨(1),29,35⟩,⟨(-1),21,5⟩,⟨(-1),17,10⟩]]
  weights := [25,4,32,2,31,18,38,7,6,8,31,4,16,4,12,7,16,61,6,100,9,1,2,55,21,21]
  sum := [((-196752810005059/16956000000000),[]),((-70659/1000),[157]),((11529/250),[17]),((141/1000),[15]),((-710692259/942000000),[57]),((841/1000),[167]),((-93/500),[16]),((41/250),[67]),((-46),[235]),((13/500),[23]),((-93/250),[25]),((-599/10),[35]),((1),[236]),((-1084349/1728000),[123]),((-62533/1000),[126]),((139/1000),[136]),((-677/1440),[256]),((-55/72),[156]),((18/125),[267]),((163/500),[127]),((-87803/1000),[567]),((29/1000),[356]),((407/500),[357]),((-417/1000),[367]),((163/500),[12]),((467/1000),[13]),((-371/1000),[27]),((-10177/1000),[36]),((-23/200),[237]),((-12/125),[37]),((19/40),[257]),((93/1000),[247]),((-93/1000),[245]),((-93/1000),[24]),((-1023/200),[56])]
  box := [20,54,4,38,2,36,13,47,21,55,3,37,14,48,22,56,5,39,7,41,9,43,23,57,15,49,16,50,18,52,27,61,19,53,29,63,17,51,33,67,30,64,31,65,32,66,0,34,1,35,8,42,10,44,24,58,11,45,28,62,26,60,25,59,6,40,12,46]

theorem affinermmmmmmppp_checked : affinermmmmmmppp.check tablermmmmmmppp stagermmmmmmppp.records = true := by decide +kernel

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
