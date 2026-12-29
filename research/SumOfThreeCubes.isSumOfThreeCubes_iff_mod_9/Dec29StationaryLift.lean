import Dec27CRLift

/-! Centred lifts of a scaled function on the class one modulo three. -/
namespace ThreeCubesResearch.Stationary

open CubicReturn.Line

variable {M n a b : ℤ}

theorem lift (f : ℤ → ℤ) (s d : ℤ) (hd : (d:ZMod 3) ≠ 0)
    (h : s ∣ n - f 1)
    (inc : ∀ x y : ℤ, ∃ q : ℤ, f (1+3*(x+y)) = f (1+3*x)+s*y*(d+3*q))
    (hM : 0 < M) (H : ℤ) (k : ℕ) :
    ∃ x v : ℤ, n = f x + s*3^k*v ∧ (3:ℤ) ∣ x-1 ∧ |M*x-H| ≤ 3*M*3^k := by
  have ini : s ∣ f (1+3*0)-n := by simpa using dvd_neg.mpr h
  obtain ⟨u,l,hu⟩ := affine_lift 3 s d (fun x => f (1+3*x)-n) hd ini
    (fun x y => by
      obtain ⟨q,hq⟩ := inc x y
      exact ⟨q,by rw [hq]; push_cast;ring⟩) k
  let t := (M*(1+3*u)-H)/(3*M*3^k)
  have hp : (0:ℤ) < 3*M*3^k := by positivity
  obtain ⟨q,hq⟩ := inc u (3^k*(-t))
  change f (1+3*u)-n = s*(↑(3:ℕ):ℤ)^k*l at hu
  push_cast at hu
  refine ⟨1+3*(u+3^k*(-t)), t*(d+3*q)-l, ?_, ⟨u+3^k*(-t),by ring⟩, ?_⟩
  · rw [hq]
    linear_combination -hu
  · have he : M*(1+3*(u+3^k*(-t)))-H = (M*(1+3*u)-H)%(3*M*3^k) := by
      rw [Int.emod_def]
      unfold t
      ring
    rw [he,abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact (Int.emod_lt_of_pos _ hp).le

theorem cube (ha : (a:ZMod 3) ≠ 0) (h : (9:ℤ) ∣ n-a)
    (hM : 0 < M) (H : ℤ) (k : ℕ) :
    ∃ x v : ℤ, n = a*x^3 + 9*3^k*v ∧ (3:ℤ) ∣ x-1 ∧ |M*x-H| ≤ 3*M*3^k := by
  exact lift (fun x => a*x^3) 9 a ha (by simpa using h)
    (fun x y => ⟨a*(2*x+y+3*x^2+3*x*y+y^2),by ring⟩) hM H k

theorem square (ha : (a:ZMod 3) ≠ 0) (b : ℤ) (h : (3:ℤ) ∣ n-a)
    (hM : 0 < M) (H : ℤ) (k : ℕ) :
    ∃ x v : ℤ, n = a*x^2 + 3*b*x^3 + 3*3^k*v ∧
      (3:ℤ) ∣ x-1 ∧ |M*x-H| ≤ 3*M*3^k := by
  apply lift (fun x => a*x^2+3*b*x^3) 3 (2*a) (by
    push_cast
    exact mul_ne_zero (by decide) ha) _ _ hM H k
  · obtain ⟨l,hl⟩ := h
    exact ⟨l-b,by linear_combination hl⟩
  · intro x y
    exact ⟨a*(2*x+y)+3*b*(1+6*x+3*y+9*x^2+9*x*y+3*y^2),by ring⟩

#print axioms lift
#print axioms cube
#print axioms square

end ThreeCubesResearch.Stationary
