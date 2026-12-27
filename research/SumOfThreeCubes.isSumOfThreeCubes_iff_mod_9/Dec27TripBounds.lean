import Dec27TripAllHeight

/-! Effective finite search in the chart where h times the input sum is integral. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.grid (hp : 0 < h) (hc : IsCoprime A h)
    (hk : 0 < k) (hg : IsCoprime g k)
    (ha : a*h=A) (hw : w*k=g) (hm : s*h=M) : Grid n h A M g k S W := by
  have hh : (h:ℚ)≠0 := by exact_mod_cast hp.ne'
  have hj : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  refine ⟨r.level,hp,hk,hc,hg,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (M:ℚ)≠0 by rw [←hm];exact mul_ne_zero r.pair hh)
  · exact_mod_cast (show (g:ℚ)≠0 by rw [←hw];exact mul_ne_zero r.diff hj)
  · have e : (M:ℚ)*(M^2*(k:ℚ)^2+3*(h:ℚ)^2*g^2)=
        4*((n:ℚ)*h^3-A^3)*k^2 := by
      rw [←ha,←hm,←hw]
      linear_combination -((h:ℚ)^3*k^2)*r.source
    exact_mod_cast e
  · have hf := r.add
    unfold denom sumNum at hf
    have ho : (S:ℚ)*(3*n*h*(M:ℚ)^2*k^2+(5*n*(h:ℚ)^3-4*(A:ℚ)^3)*g^2)=
        12*n*(n*(h:ℚ)^3-A^3)*k^2 := by
      rw [←ha,←hm,←hw]
      linear_combination (h:ℚ)^3*k^2*hf-3*n*(h:ℚ)^3*k^2*r.source
    unfold disc
    exact_mod_cast ho
  · have hf := r.sub
    unfold denom diffNum at hf
    have ho : (g:ℚ)*(9*(A:ℚ)^3*n*h*M^2*k^2+
        (11*(A:ℚ)^3*(n*h^3)-8*((A:ℚ)^3)^2-8*((n:ℚ)*h^3)^2)*g^2) =
        3*(A:ℚ)^3*k*(3*n*h*(M:ℚ)^2*k^2+(5*n*(h:ℚ)^3-4*(A:ℚ)^3)*g^2)*W := by
      rw [←ha,←hm,←hw]
      linear_combination -((h:ℚ)^6*k^3)*hf
    unfold disc beta
    exact_mod_cast ho

theorem Contact.bounds (hp : 0 < h) (hc : IsCoprime A h)
    (hk : 0 < k) (hg : IsCoprime g k)
    (ha : a*h=A) (hw : w*k=g) (hm : s*h=M) :
    h ≤ 2519424*n^6 ∧ g^2 ≤ 69984*n^5*h ∧ |A|^3 ≤ 8*n^2*|g|^3 ∧
      k ≤ 16*(A^6+(n*h^3)^2) ∧ |M|^3 ≤ 4*(n*h^3+|A|^3) := by
  have d := r.grid hp hc hk hg ha hw hm
  exact ⟨d.height,d.diff_size,d.num_bound,d.den_size,d.sum_size⟩

#print axioms Contact.bounds

end Return
end ThreeCubesResearch.NormPell.Trip
