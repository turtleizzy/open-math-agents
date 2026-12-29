import Dec29ICNOrder

/-! The index at the ramified prime and the lattice of a universal input. -/
namespace ThreeCubesResearch.ICN.Tensor
open Matrix

theorem index_three {R : Type*} [CommRing R] (h : (3:R) = 0) (p q v : V R) :
    G p q v = v 0 * v 1 ^ 2 * (p 0 * q 1 - p 1 * q 0) ^ 3 := by
  rw [G, T, H, ← mulVec_mulVec]
  simp only [vec3_dotProduct, Matrix.mulVec, cross_apply, adjugate_fin_three]
  simp [P,h]
  ring

theorem cross_exists (x y z : ℤ) : ∃ p q : V ℤ, p ⨯₃ q = ![x,y,z] := by
  obtain ⟨X,hX⟩ := Int.gcd_dvd_left x y
  obtain ⟨Y,hY⟩ := Int.gcd_dvd_right x y
  by_cases h : (Int.gcd x y : ℤ) = 0
  · rw [h, zero_mul] at hX hY
    rw [hX, hY]
    exact ⟨![1,0,0], ![0,z,0], by simp [cross_apply]⟩
  let g := (Int.gcd x y : ℤ)
  let A := Int.gcdA x y
  let B := Int.gcdB x y
  have h₁ : X*A + Y*B = 1 := by
    apply mul_left_cancel₀ h
    change g * _ = g * _
    rw [mul_add, ← mul_assoc, ← mul_assoc g, ← hX, ← hY, mul_one]
    exact (Int.gcd_eq_gcd_ab x y).symm
  refine ⟨![Y,-X,0], ![z*A,z*B,-g], ?_⟩
  rw [cross_apply]
  ext i
  fin_cases i <;> simp
  · change X * g = x
    rw [mul_comm, ← hX]
  · change Y * g = y
    rw [mul_comm, ← hY]
  · linear_combination z*h₁

def simple (m : ℤ) : V ℤ := ![1,m,0]
def entry (m x y z : ℤ) : V ℤ := ![x,y+m*z,z]
def sample (m x y z : ℤ) : V ℤ := ![-x-m*y+m*z,m*(y-z),x-m*z]
def cubic (m x y z : ℤ) : ℤ := m^2*z^3 + 3*x*y*(x+m*y-2*m*z)

theorem simple_f (m : ℤ) : f (simple m) = m := by simp [f,simple]

theorem simple_adj (m x y z : ℤ) :
    (N (simple m)).adjugate *ᵥ entry m x y z = sample m x y z := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct, adjugate_fin_three]
  fin_cases i <;> simp [N, simple, sample, entry] <;> ring

theorem simple_F (m x y z : ℤ) :
    F (sample m x y z) = -m * cubic m x y z := by
  simp [F, sample, cubic]
  ring

theorem simple_G (m x y z : ℤ) (hm : m ≠ 0) :
    ∃ p q : V ℤ, H p q (simple m) = sample m x y z ∧
      G p q (simple m) = cubic m x y z := by
  obtain ⟨p,q,h⟩ := cross_exists x (y+m*z) z
  change p ⨯₃ q = entry m x y z at h
  have he : H p q (simple m) = sample m x y z := by rw [H_eq, h, simple_adj]
  refine ⟨p,q,he,?_⟩
  have hf := compose p q (simple m)
  rw [he, simple_F, simple_f] at hf
  exact (mul_left_cancel₀ (neg_ne_zero.mpr hm) hf).symm

theorem sample_iff (m : ℤ) (w : V ℤ) :
    (∃ x y z, sample m x y z = w) ↔ m ∣ w 1 ∧ m ∣ w 0 + w 2 := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨⟨y-z,rfl⟩,⟨-y, by simp [sample]; ring⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    refine ⟨w 2 + m*(-t-s),-t,-t-s,?_⟩
    ext i
    fin_cases i <;> simp [sample]
    · linear_combination -ht
    · linear_combination -hs

#print axioms index_three
#print axioms cross_exists
#print axioms simple_adj
#print axioms simple_F
#print axioms simple_G
#print axioms sample_iff
end ThreeCubesResearch.ICN.Tensor
