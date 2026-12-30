import Dec30NXHIff

/-! A polynomial norm transformation of determinant 4096 after division by 27. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Seven

def Q (t : ℤ) := 1+4*t-8*t^2

def K (t : ℤ) :=
  -3367 + 26936*t - 215488*t^2
     + 704192*t^3 + 398144*t^4 - 26272768*t^5 + 227540992*t^6
     - 1364074496*t^7 + 6378299392*t^8 - 23746314240*t^9 + 70794608640*t^10
     - 169114337280*t^11 + 322953543680*t^12 - 489756295168*t^13 + 582169395200*t^14
     - 531737083904*t^15 + 363008622592*t^16 - 178106925056*t^17 + 59055800320*t^18
     - 11811160064*t^19 + 1073741824*t^20

def P (t : ℤ) :=
  0 + 0*t + 833088*t^2
     - 5278464*t^3 + 24473088*t^4 - 51900416*t^5 - 182501376*t^6
     + 2712993792*t^7 - 17468358656*t^8 + 78511865856*t^9 - 268763136000*t^10
     + 719086157824*t^11 - 1515649499136*t^12 + 2513008852992*t^13 - 3242901635072*t^14
     + 3194650361856*t^15 - 2336999079936*t^16 + 1220844453888*t^17 - 428422987776*t^18
     + 90194313216*t^19 - 8589934592*t^20

def T (t : ℤ) := 4096+t*P t

set_option maxHeartbeats 12000000 in
theorem unit (t : ℤ) :
    T t*(T t+Q t^2*K t)+Q t*(-4*t)^3*K t^2=27^2*4096 := by
  unfold T K P Q
  ring

#print axioms unit
end Toric.Seven

end ThreeCubesResearch.NX
