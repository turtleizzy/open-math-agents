import Dec30NXTGapForm

/-! From the exact conic and cube separation identities to quintic growth. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {T U V R g E n J c C : ℤ}

theorem scale_gap (ht : 0<T) (hu : 0<U) (hv : 0<V) (hr : 0<R)
    (h : T≤U^2*g^2*R) (p : 729*g^2*T^2≤E^6)
    (e : V*n*J*T=E*(V*T+U*R^2)) :
    46656*U*R^5 ≤ V^3*n^6*J^6 := by
  have i : 729*T^3≤U^2*R*E^6 := by
    calc
      _ = T*(729*T^2) := by ring
      _ ≤ U^2*g^2*R*(729*T^2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = U^2*R*(729*g^2*T^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)
  have j : 4*V*T*U*R^2 ≤ (V*T+U*R^2)^2 := by
    nlinarith only [sq_nonneg (V*T-U*R^2)]
  apply le_of_mul_le_mul_left _ (show 0<U^2*R*V^3*T^6 by positivity)
  calc
    _ = 729*T^3*(4*V*T*U*R^2)^3 := by ring
    _ ≤ U^2*R*E^6*((V*T+U*R^2)^2)^3 :=
      mul_le_mul i (pow_le_pow_left₀ (by positivity) j 3) (by positivity) (by positivity)
    _ = U^2*R*(E*(V*T+U*R^2))^6 := by ring
    _ = _ := by rw [←e];ring

theorem scale_fifth (hv : 0<V) (cn : C≠0) (oo : |c| ≤ |C|)
    (h : 46656*U*|c*C|^5 ≤ V^3*n^6*(C-c)^6) :
    729*U*|c|^5 ≤ V^3*n^6*|C| := by
  have t : |C-c| ≤ 2*|C| := by linarith only [oo,abs_sub C c]
  have b : (C-c)^6 ≤ (2*|C|)^6 := by
    rw [← show |C-c|^6=(C-c)^6 by rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_abs,pow_mul]]
    exact pow_le_pow_left₀ (abs_nonneg _) t _
  apply le_of_mul_le_mul_left _ (show 0<64*|C|^5 by positivity)
  calc
    _ = 46656*U*|c*C|^5 := by rw [abs_mul];ring
    _ ≤ _ := h
    _ ≤ V^3*n^6*(2*|C|)^6 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

#print axioms scale_gap
#print axioms scale_fifth
end Toric

end ThreeCubesResearch.NX
