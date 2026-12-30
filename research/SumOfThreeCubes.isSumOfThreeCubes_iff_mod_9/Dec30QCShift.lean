import Dec30QCFormula
import Mathlib.Data.Int.Basic

/-! The numerator near a³ = b³ at three and residue identities for its coefficients. -/
namespace ThreeCubesResearch.QC

def w0 (w v : ℤ) :=
  -46656*w^12 + 575424*w^11*v - 2902176*w^10*v^2 + 7513408*w^9*v^3 - 9981936*w^8*v^4 +
    5080752*w^7*v^5 + 1452504*w^6*v^6 - 1251792*w^5*v^7 - 587304*w^4*v^8 - 104496*w^3*v^9 -
    9432*w^2*v^10 - 432*w*v^11 - 8*v^12

def w1 (w v : ℤ) :=
  204120*w^12 - 2083968*w^11*v + 7948692*w^10*v^2 - 12850924*w^9*v^3 + 4663188*w^8*v^4 +
    7590204*w^7*v^5 - 2634612*w^6*v^6 - 3294540*w^5*v^7 - 1076076*w^4*v^8 - 177516*w^3*v^9 -
    16272*w^2*v^10 - 792*w*v^11 - 16*v^12

def w2 (w v : ℤ) :=
  -379080*w^12 + 2838240*w^11*v - 6684012*w^10*v^2 + 3477484*w^9*v^3 + 4618404*w^8*v^4 -
    1204092*w^7*v^5 - 2922732*w^6*v^6 - 1559412*w^5*v^7 - 434628*w^4*v^8 - 71028*w^3*v^9 -
    6840*w^2*v^10 - 360*w*v^11 - 8*v^12

def w3 (w v : ℤ) :=
  42120*w^8 - 194760*w^7*v + 144280*w^6*v^2 + 156888*w^5*v^3 + 115560*w^4*v^4 + 51240*w^3*v^5 +
    11592*w^2*v^6 + 1224*w*v^7 + 48*v^8

def w4 (w v : ℤ) :=
  -2520*w^4 + 5072*w^3*v + 5472*w^2*v^2 + 1584*w*v^3 + 120*v^4

def shifted (w v z n s : ℤ) :=
  poly (w0 w v) (w1 w v) (w2 w v) (w3 w v) (w4 w v) 64 z n s

set_option maxHeartbeats 1500000

theorem p_shift {a b n s w : ℤ} (h : a^3=b^3+9*w) :
    pNum a b n s = 3^18 * shifted w (b^3) (a*w) n s := by
  unfold pNum whole shifted poly
  rw [h]
  unfold p0 p1 p2 p3 p4 w0 w1 w2 w3 w4
  ring

theorem p0_residue (u v : ℤ) : 3 ∣ p0 u v + (u-v)^9*(u+v)^3 := by
  refine ⟨-21*u^12 + 2622*u^11*v - 134940*u^10*v^2 + 3714282*u^9*v^3 - 57724281*u^8*v^4 +
    480604572*u^7*v^5 - 1679847912*u^6*v^6 + 46092708*u^5*v^7 + 186373161*u^4*v^8 - 5449578*u^3*v^9
    - 6953988*u^2*v^10 + 114690*u*v^11 + 87381*v^12,?_⟩
  unfold p0
  ring

theorem p2_residue (u v : ℤ) : 3 ∣ p2 u v + (u-v)^9*(u+v)^3 := by
  refine ⟨-173*u^12 + 13758*u^11*v - 387472*u^10*v^2 + 4315254*u^9*v^3 - 9730269*u^8*v^4 -
    67923960*u^7*v^5 - 249617184*u^6*v^6 - 393730956*u^5*v^7 - 250220343*u^4*v^8 - 47845546*u^3*v^9
    - 18550788*u^2*v^10 + 468994*u*v^11 + 87381*v^12,?_⟩
  unfold p2
  ring


theorem w0_residue (w v : ℤ) : 3 ∣ w0 w v - v^3*(w+v)^9 := by
  refine ⟨-15552*w^12 + 191808*w^11*v - 967392*w^10*v^2 + 2504469*w^9*v^3 - 3327315*w^8*v^4 +
    1693572*w^7*v^5 + 484140*w^6*v^6 - 417306*w^5*v^7 - 195810*w^4*v^8 - 34860*w^3*v^9 -
    3156*w^2*v^10 - 147*w*v^11 - 3*v^12,?_⟩
  unfold w0
  ring

theorem w2_residue (w v : ℤ) : 3 ∣ w2 w v - v^3*(w+v)^9 := by
  refine ⟨-126360*w^12 + 946080*w^11*v - 2228004*w^10*v^2 + 1159161*w^9*v^3 + 1539465*w^8*v^4 -
    401376*w^7*v^5 - 974272*w^6*v^6 - 519846*w^5*v^7 - 144918*w^4*v^8 - 23704*w^3*v^9 -
    2292*w^2*v^10 - 123*w*v^11 - 3*v^12,?_⟩
  unfold w2
  ring

theorem w3_residue (w v : ℤ) : 3 ∣ w3 w v - v^2*w^6 := by
  refine ⟨14040*w^8 - 64920*w^7*v + 48093*w^6*v^2 + 52296*w^5*v^3 + 38520*w^4*v^4 + 17080*w^3*v^5 +
    3864*w^2*v^6 + 408*w*v^7 + 16*v^8,?_⟩
  unfold w3
  ring

theorem w0_last (w v : ℤ) : 2187 ∣ w0 (-v+3*w) v - 729*v^12 := by
  refine ⟨-11337408*w^12 + 91958976*w^11*v - 332400672*w^10*v^2 + 706030272*w^9*v^3 -
    978720624*w^8*v^4 + 930521520*w^7*v^5 - 621048744*w^6*v^6 + 292950288*w^5*v^7 -
    96971616*w^4*v^8 + 22001088*w^3*v^9 - 3254784*w^2*v^10 + 282624*w*v^11 - 10923*v^12,?_⟩
  unfold w0
  ring

theorem w1_last (w v : ℤ) : 243 ∣ w1 (-v+3*w) v := by
  refine ⟨446410440*w^12 - 3304854432*w^11*v + 10775655180*w^10*v^2 - 20400861204*w^9*v^3 +
    24918482628*w^8*v^4 - 20660076756*w^7*v^5 + 11924718768*w^6*v^6 - 4835974176*w^5*v^7 +
    1371278016*w^4*v^8 - 265965504*w^3*v^9 + 33595392*w^2*v^10 - 2488320*w*v^11 + 81920*v^12,?_⟩
  unfold w1
  ring

theorem w2_last (w v : ℤ) : 81 ∣ w2 (-v+3*w) v := by
  refine ⟨-2487143880*w^12 + 16155806400*w^11*v - 45871546428*w^10*v^2 + 75285872172*w^9*v^3 -
    79656509052*w^8*v^4 + 57401192700*w^7*v^5 - 29002200768*w^6*v^6 + 10398278016*w^5*v^7 -
    2637116352*w^4*v^8 + 463217152*w^3*v^9 - 53682176*w^2*v^10 + 3696640*w*v^11 - 114688*v^12,?_⟩
  unfold w2
  ring


#print axioms p_shift
#print axioms p0_residue
#print axioms p2_residue
#print axioms w0_residue
#print axioms w2_residue
#print axioms w3_residue
#print axioms w0_last
#print axioms w1_last
#print axioms w2_last

end ThreeCubesResearch.QC
