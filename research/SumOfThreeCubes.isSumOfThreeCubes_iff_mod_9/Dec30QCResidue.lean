import Dec30QCFormula
import Mathlib.Data.Int.Basic

/-! Exact coefficient reduction modulo 3¹⁰ for the chart numerator at a
mark. All four remainders are certified by displayed polynomial quotients. -/
namespace ThreeCubesResearch.QC

open AGI.Quintic

def value (x t : ℤ) :=
  p0 x 1 + p1 x 1*t + p2 x 1*t^2 + p3 x 1*(x*(x-1)^3)*t^3 +
    p4 x 1*(x*(x-1)^3)^2*t^4 + 64*(x*(x-1)^3)^3*t^5

theorem value_at (y t : ℤ) : value (y^3) t = pack P (y^3) t := by
  have h := p_clear y 1 t 1
  simp only [one_pow,one_mul,mul_one] at h
  rw [←h]
  unfold value pNum whole poly
  simp only [one_pow]
  ring

set_option maxHeartbeats 1750000

def short (w m : ℤ) :=
  19683*w^3*m^3 + 13122*w^3*m^2 + 21870*w^3*m - 26973*w^3 - 6561*w^2*m^3 - 13122*w^2*m^2 -
    7290*w^2*m + 9477*w^2 - 13122*w*m^5 - 24057*w*m^4 - 26973*w*m^3 - 972*w*m^2 - 11907*w*m -
    10449*w - 8991*m^5 - 18387*m^4 - 26028*m^3 - 15228*m^2 + 22923*m + 24570

theorem short_mod (w m : ℤ) : 59049 ∣ value (-1+9*w) (3*m) - short w m := by
  refine ⟨74384733888*w^12*m^5 - 108477736920*w^12*m^4 + 67152884760*w^12*m^3 -
    22384294920*w^12*m^2 + 4017693960*w^12*m - 306110016*w^12 - 173564379072*w^11*m^5 +
    483500770272*w^11*m^4 - 482123275200*w^11*m^3 + 227286686880*w^11*m^2 - 51732592704*w^11*m +
    4591650240*w^11 + 184584339648*w^10*m^5 - 545602839768*w^10*m^4 + 1155182672880*w^10*m^3 -
    877317683148*w^10*m^2 + 269816847228*w^10*m - 29267518752*w^10 - 118260502848*w^9*m^5 +
    284359198752*w^9*m^4 - 1144038000816*w^9*m^3 + 1591656583356*w^9*m^2 - 721729236852*w^9*m +
    102602282688*w^9 + 50814262656*w^8*m^5 - 77569128360*w^8*m^4 + 724953548448*w^8*m^3 -
    1345533265476*w^8*m^2 + 1024473302388*w^8*m - 213601700592*w^8 - 15418874880*w^7*m^5 +
    10311372576*w^7*m^4 - 314855881488*w^7*m^3 + 473359695012*w^7*m^2 - 704220377292*w^7*m +
    265644928944*w^7 + 3386105856*w^6*m^5 - 415337544*w^6*m^4 + 91163012976*w^6*m^3 -
    120762565956*w^6*m^2 + 166666233420*w^6*m - 189052094664*w^6 - 541956096*w^5*m^5 +
    63242208*w^5*m^4 - 17369231760*w^5*m^3 + 23498741196*w^5*m^2 + 1365843708*w^5*m +
    71861009616*w^5 + 62705664*w^4*m^5 - 50759136*w^4*m^4 + 2206317960*w^4*m^3 - 2877963660*w^4*m^2
    - 7652686092*w^4*m - 15533627368*w^4 - 5111808*w^3*m^5 + 11682560*w^3*m^4 - 193643099*w^3*m^3 +
    195637562*w^3*m^2 + 1555022654*w^3*m + 1988492325*w^3 + 278528*w^2*m^5 - 1268608*w^2*m^4 +
    12181657*w^2*m^3 - 7514158*w^2*m^2 - 149393870*w^2*m - 149711605*w^2 - 9102*w*m^5 + 68817*w*m^4
    - 522155*w*m^3 + 284788*w*m^2 + 7325907*w*m + 6137433*w + 135*m^5 - 1509*m^4 + 11212*m^3 -
    10844*m^2 - 147859*m - 105842,?_⟩
  unfold value short p0 p1 p2 p3 p4
  ring

theorem test_one (w m : ℤ) : 81 ∣ short w m - 27*(1-m^3) := by
  refine ⟨243*w^3*m^3 + 162*w^3*m^2 + 270*w^3*m - 333*w^3 - 81*w^2*m^3 - 162*w^2*m^2 - 90*w^2*m +
    117*w^2 - 162*w*m^5 - 297*w*m^4 - 333*w*m^3 - 12*w*m^2 - 147*w*m - 129*w - 111*m^5 - 227*m^4 -
    321*m^3 - 188*m^2 + 283*m + 303,?_⟩
  unfold short
  ring

theorem test_two (w u : ℤ) : 2187 ∣ short w (1+3*u) - 729*(1-u^3-w^3) := by
  refine ⟨243*w^3*u^3 + 297*w^3*u^2 + 147*w^3*u + 13*w^3 - 81*w^2*u^3 - 135*w^2*u^2 - 73*w^2*u -
    8*w^2 - 1458*w*u^5 - 3321*w*u^4 - 3141*w*u^3 - 1471*w*u^2 - 352*w*u - 40*w - 999*u^5 - 2346*u^4
    - 2339*u^3 - 1208*u^2 - 280*u - 10,?_⟩
  unfold short
  ring

theorem test_three (z u : ℤ) : 59049 ∣ short (1-u+3*z) (1+3*u) - 19683*(1-u^3-z^3) := by
  refine ⟨243*z^3*u^3 + 297*z^3*u^2 + 147*z^3*u + 13*z^3 - 243*z^2*u^4 - 81*z^2*u^3 + 105*z^2*u^2 +
    110*z^2*u + 10*z^2 - 81*z*u^5 - 414*z*u^4 - 405*z*u^3 - 172*z*u^2 - 13*z*u - 2*z + 45*u^6 +
    45*u^5 - 92*u^4 - 152*u^3 - 90*u^2 - 20*u - 2,?_⟩
  unfold short
  ring


#print axioms value_at
#print axioms short_mod
#print axioms test_one
#print axioms test_two
#print axioms test_three

end ThreeCubesResearch.QC
