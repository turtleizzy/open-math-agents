import Dec30NXGRow

/-! A congruence class preserves cubing at three and a prescribed scaled condition at another modulus. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n s x y : ℤ}

structure Hybrid (n s x : ℤ) : Prop where
  nz : x≠0
  ram : Local 3 x
  tame : Local n (s*x)

theorem Hybrid.minus (h : Hybrid n s x) : Hybrid (-n) s (-x) :=
  ⟨neg_ne_zero.mpr h.nz,h.ram.neg,by rw [mul_neg]; exact h.tame.minus.neg⟩

theorem Hybrid.congr (h : Hybrid n s x) (cp : IsCoprime 3 n)
    (u : 9*n*x ∣ y-x) : Hybrid n s y := by
  obtain ⟨t,ht⟩ := u
  let z := 1+9*n*t
  have hy : y=x*z := by unfold z;linear_combination ht
  have zn : z≠0 := by rw [show z=1+9*(n*t) by unfold z;ring];omega
  have r : Local 3 z := three ⟨n*t,by unfold z;ring⟩
  have l : Local n z := away ⟨9*t,by unfold z;ring⟩ cp
  rw [hy]
  exact ⟨mul_ne_zero h.nz zn,h.ram.mul r,by rw [← mul_assoc];exact h.tame.mul l⟩

def Both (n s : ℤ) : Test := fun a b c _ => Hybrid n s a ∧ Hybrid n s b ∧ Hybrid n s c

theorem both_stable (hn : n≠0) (cp : IsCoprime 3 n) (s : ℤ) : Stable (Both n s) := by
  constructor
  · exact fun v => ⟨v.2.1,v.1,v.2.2⟩
  · exact fun v => ⟨v.2.2,v.2.1,v.1⟩
  intro a b c _ v
  obtain ⟨i,j,k⟩ := v
  have an := i.nz
  have bn := j.nz
  have cn := k.nz
  refine ⟨9*n*a*b*c,by positivity,?_⟩
  intro A B C _ ha hb hc _
  exact ⟨i.congr cp ((show 9*n*a ∣ 9*n*a*b*c from ⟨b*c,by ring⟩).trans ha),
    j.congr cp ((show 9*n*b ∣ 9*n*a*b*c from ⟨a*c,by ring⟩).trans hb),
    k.congr cp ((show 9*n*c ∣ 9*n*a*b*c from ⟨a*b,by ring⟩).trans hc)⟩

#print axioms Hybrid.congr
#print axioms both_stable
end Toric

end ThreeCubesResearch.NX
