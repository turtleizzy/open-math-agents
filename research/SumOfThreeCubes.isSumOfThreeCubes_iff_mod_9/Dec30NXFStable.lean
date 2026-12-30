import Dec30NXFSign

/-! At a nonzero multiple of three, simultaneous local cube conditions on scaled entries persist in a finite congruence class. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n m s x y : ℤ}

theorem Local.lower (h : Local m x) (u : n ∣ m) : Local n x := by
  intro k
  obtain ⟨t,e⟩ := h k
  exact ⟨t,(pow_dvd_pow_of_dvd u _).trans e⟩

def Scaled (n s : ℤ) : Test := fun a b c d => Full n (s*a) (s*b) (s*c) d

theorem scaled_stable (hn : 3 ∣ n) (nz : n≠0) (s : ℤ) : Stable (Scaled n s) := by
  have lift {x y : ℤ} (e : s*x≠0 ∧ Local n (s*x)) (f : 3*n*x ∣ y-x) :
      s*y≠0 ∧ Local n (s*y) := by
    obtain ⟨t,ht⟩ := f
    have hy : s*y=s*x*(1+3*n*t) := by linear_combination s*ht
    have u : 1+3*n*t≠0 := by rw [mul_assoc];omega
    have m : 9 ∣ 3*n := by simpa using mul_dvd_mul (dvd_refl (3:ℤ)) hn
    have r : Local n (1+3*n*t) :=
      (deep m ⟨t,by ring⟩).lower (dvd_mul_left _ _)
    rw [hy]
    exact ⟨mul_ne_zero e.1 u,e.2.mul r⟩
  constructor
  · exact fun v => ⟨v.2.1,v.1,v.2.2⟩
  · exact fun v => ⟨v.2.2,v.2.1,v.1⟩
  intro a b c _ v
  obtain ⟨i,j,k⟩ := v
  have an := right_ne_zero_of_mul i.1
  have bn := right_ne_zero_of_mul j.1
  have cn := right_ne_zero_of_mul k.1
  refine ⟨3*n*a*b*c,by positivity,?_⟩
  intro A B C _ ha hb hc _
  exact ⟨lift i ((show 3*n*a ∣ 3*n*a*b*c from ⟨b*c,by ring⟩).trans ha),
    lift j ((show 3*n*b ∣ 3*n*a*b*c from ⟨a*c,by ring⟩).trans hb),
    lift k ((show 3*n*c ∣ 3*n*a*b*c from ⟨a*b,by ring⟩).trans hc)⟩

theorem Scaled.minus {a b c d : ℤ} (h : Scaled n s a b c d) :
    Scaled (-n) s (-a) (-b) (-c) (-d) := by
  obtain ⟨⟨an,i⟩,⟨bn,j⟩,cn,k⟩ := h
  unfold Scaled
  rw [mul_neg,mul_neg,mul_neg]
  exact ⟨⟨neg_ne_zero.mpr an,i.minus.neg⟩,⟨neg_ne_zero.mpr bn,j.minus.neg⟩,
    neg_ne_zero.mpr cn,k.minus.neg⟩

#print axioms Local.lower
#print axioms scaled_stable
#print axioms Scaled.minus
end Toric

end ThreeCubesResearch.NX
