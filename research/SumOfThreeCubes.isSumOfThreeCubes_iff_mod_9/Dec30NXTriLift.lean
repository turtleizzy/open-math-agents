import Dec30NXFourteen

/-! Simultaneous cube lifting and an open condition modulo all powers of a multiple of nine. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n x y : ℤ}

theorem deep (hn : 9 ∣ n) (h : n ∣ x-1) : Local n x := by
  obtain ⟨l,rfl⟩ := hn
  let w := 3*l
  have wn : 9*l=3*w := by unfold w;ring
  rw [wn] at h ⊢
  have q (k : ℕ) : ∃ y : ℤ, w ∣ y-1 ∧ 3*w^k*w ∣ x-y^3 := by
    induction k with
    | zero => exact ⟨1,by simp,by simpa using h⟩
    | succ k ih =>
      obtain ⟨y,⟨z,hz⟩,t,ht⟩ := ih
      refine ⟨y+w^k*w*t,⟨z+w^k*t,by linear_combination hz⟩,?_⟩
      refine ⟨-t*(y+1)*z-y*w^k*t^2-l*(w^k)^2*t^3,?_⟩
      rw [pow_succ]
      have wl : w=3*l := rfl
      linear_combination ht - 3*w^k*w*t*(y+1)*hz - (w^k)^3*w^2*t^3*wl
  intro k
  obtain ⟨y,_,hy⟩ := q (2*k)
  refine ⟨y,dvd_trans ?_ hy⟩
  have r : 3*w ∣ w^2 := ⟨l,by unfold w;ring⟩
  rw [pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd r k) _) _

def Full (n : ℤ) : Test :=
  fun a b c _ => (a≠0 ∧ Local n a) ∧ (b≠0 ∧ Local n b) ∧ (c≠0 ∧ Local n c)

theorem full_stable (hn : 9 ∣ n) (nz : n≠0) : Stable (Full n) := by
  have lift {x y : ℤ} (e : x≠0 ∧ Local n x) (f : n*x ∣ y-x) : y≠0 ∧ Local n y := by
    obtain ⟨t,ht⟩ := f
    have hy : y=x*(1+n*t) := by linear_combination ht
    have u : 1+n*t≠0 := by
      obtain ⟨k,hk⟩ := hn
      rw [hk,mul_assoc]
      omega
    rw [hy]
    exact ⟨mul_ne_zero e.1 u,e.2.mul (deep hn ⟨t,by ring⟩)⟩
  constructor
  · exact fun v => ⟨v.2.1,v.1,v.2.2⟩
  · exact fun v => ⟨v.2.2,v.2.1,v.1⟩
  intro a b c _ v
  obtain ⟨i,j,k⟩ := v
  have an := i.1
  have bn := j.1
  have cn := k.1
  refine ⟨n*a*b*c,by positivity,?_⟩
  intro A B C _ ha hb hc _
  exact ⟨lift i ((show n*a ∣ n*a*b*c from ⟨b*c,by ring⟩).trans ha),
    lift j ((show n*b ∣ n*a*b*c from ⟨a*c,by ring⟩).trans hb),
    lift k ((show n*c ∣ n*a*b*c from ⟨a*b,by ring⟩).trans hc)⟩

#print axioms deep
#print axioms full_stable
end Toric

end ThreeCubesResearch.NX
