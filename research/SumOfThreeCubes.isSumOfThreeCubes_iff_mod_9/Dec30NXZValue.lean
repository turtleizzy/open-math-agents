import Dec30NXZHorner
import Dec30NXFortyTwo

/-! The polynomial approximation for the difference of two scaled cube roots. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Cubic42
open Toric.Degree42

def X (t : ℤ) := V t^2*F t
def W (t : ℤ) := X t*G t
def T (t : ℤ) :=
  -8069 - 15417*t - 56835*t^2
     + 1409778*t^3 - 8304795*t^4 + 23664015*t^5 - 46212066*t^6
     + 68005980*t^7 - 79460757*t^8 + 76272840*t^9 - 61008309*t^10
     + 41110254*t^11 - 23396283*t^12 + 11179944*t^13 - 4448358*t^14
     + 1436859*t^15 - 360855*t^16 + 65610*t^17 - 6561*t^18

def L (t : ℤ) := 3*T t-19683*(G t-X t)
def R (t : ℤ) := T t^3 + 19683^2*W t*L t

theorem Tmod (t : ℤ) : T t%27=4 := by
  suffices 27∣T t-4 by omega
  refine ⟨-299 - 571*t - 2105*t^2
     + 52214*t^3 - 307585*t^4 + 876445*t^5 - 1711558*t^6
     + 2518740*t^7 - 2942991*t^8 + 2824920*t^9 - 2259567*t^10
     + 1522602*t^11 - 866529*t^12 + 414072*t^13 - 164754*t^14
     + 53217*t^15 - 13365*t^16 + 2430*t^17 - 243*t^18,?_⟩
  unfold T
  ring

theorem Lvalue (t : ℤ) : L t =
  -24207 - 26568*t - 13041*t^2
     - 2511*t^3 + 4293*t^4 + 15147*t^5 + 10854*t^6
     - 16038*t^7 + 18225*t^8 - 16038*t^9 + 7290*t^10
     - 2916*t^11 + 729*t^12 := by
  unfold L X V F G P Q T
  ring

set_option maxHeartbeats 6200000 in
theorem Wvalue (t : ℤ) : W t =
  59049 - 945027*t + 8030664*t^2
     - 47298249*t^3 + 214524045*t^4 - 792381446*t^5 + 2467123372*t^6
     - 6627602484*t^7 + 15620808839*t^8 - 32712188026*t^9 + 61467289353*t^10
     - 104453010277*t^11 + 161555553326*t^12 - 228635172054*t^13 + 297368975397*t^14
     - 356760489021*t^15 + 396022690485*t^16 - 407787043175*t^17 + 390324882313*t^18
     - 347880287979*t^19 + 289075912966*t^20 - 224174658734*t^21 + 162337838364*t^22
     - 109807456571*t^23 + 69373775548*t^24 - 40919431860*t^25 + 22515969709*t^26
     - 11543989643*t^27 + 5505571287*t^28 - 2437116587*t^29 + 998508097*t^30
     - 377287515*t^31 + 130880001*t^32 - 41444349*t^33 + 11892447*t^34
     - 3063211*t^35 + 699428*t^36 - 139176*t^37 + 23558*t^38
     - 3271*t^39 + 351*t^40 - 26*t^41 + 1*t^42 := by
  unfold W X V F G P Q
  ring

#print axioms Tmod
#print axioms Lvalue
#print axioms Wvalue
end Cubic42

end ThreeCubesResearch.NX
