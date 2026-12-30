import Dec30NXDuoMixed

/-! Elementary cube lifting at an arbitrary signed modulus prime to three, and at three itself. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

def ModCube (m x : ℤ) : Prop := ∃ y : ℤ, m ∣ x-y^3

def Local (m x : ℤ) : Prop := ∀ k : ℕ, ModCube (m^k) x

variable {x m : ℤ}

theorem Local.neg (h : Local m x) : Local m (-x) := by
  intro k
  obtain ⟨y,w,hw⟩ := h k
  exact ⟨-y,-w,by linear_combination -hw⟩

theorem Local.scale (h : Local m x) (z : ℤ) : Local m (z^3*x) := by
  intro k
  obtain ⟨y,w,hw⟩ := h k
  exact ⟨z*y,z^3*w,by linear_combination z^3*hw⟩

theorem away (h : m ∣ x-1) (cp : IsCoprime 3 m) : Local m x := by
  obtain ⟨u,v,hv⟩ := cp
  have q (k : ℕ) : ∃ y : ℤ, m ∣ y-1 ∧ m^k*m ∣ x-y^3 := by
    induction k with
    | zero => exact ⟨1,by simp,by simpa using h⟩
    | succ k ih =>
      obtain ⟨y,⟨w,hw⟩,t,ht⟩ := ih
      refine ⟨y+m^k*m*u*t, ⟨w+m^k*u*t,by linear_combination hw⟩,?_⟩
      refine ⟨t*(v-3*u*(y+1)*w)-3*y*m^k*u^2*t^2-(m^k)^2*m*u^3*t^3,?_⟩
      rw [pow_succ]
      linear_combination ht - m^k*m*t*hv - 3*m^k*m*u*t*(y+1)*hw
  intro k
  obtain ⟨y,_,h⟩ := q k
  exact ⟨y,(dvd_mul_right _ _).trans h⟩

theorem three (h : 9 ∣ x-1) : Local 3 x := by
  have q (k : ℕ) : ∃ y : ℤ, 3 ∣ y-1 ∧ 9*3^k ∣ x-y^3 := by
    induction k with
    | zero => exact ⟨1,by simp,by simpa using h⟩
    | succ k ih =>
      obtain ⟨y,⟨w,hw⟩,t,ht⟩ := ih
      refine ⟨y+3*3^k*t,⟨w+3^k*t,by linear_combination hw⟩,?_⟩
      refine ⟨-t*(y+1)*w-y*3^k*t^2-(3^k)^2*t^3,?_⟩
      rw [pow_succ]
      linear_combination ht - 9*3^k*t*(y+1)*hw
  intro k
  obtain ⟨y,_,h⟩ := q k
  exact ⟨y,(dvd_mul_left _ _).trans h⟩

#print axioms away
#print axioms three
end Toric

end ThreeCubesResearch.NX
