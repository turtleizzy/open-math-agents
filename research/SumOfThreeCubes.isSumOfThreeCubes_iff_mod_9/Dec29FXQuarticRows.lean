import Dec29FXAllScalar

/-! Transversality of the quartic and the cubic, and the two local congruence tests. -/
namespace ThreeCubesResearch.FX.Quartic
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh ThreeCubesResearch.FX.AllMetric

section
variable {K : Type*} [Field K] {x y z a : K}

private theorem same_or_zero (h : x^3 = a*x^2) : x = 0 ∨ x = a := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  linear_combination h

theorem transversal (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (hf : x^3+y^3+z^3 = 0)
    (hx : x^3 = a*x^2) (hy : y^3 = a*y^2) (hz : z^3 = a*z^2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases ha : a = 0
  · simp [ha] at hx hy hz
    exact ⟨hx,hy,hz⟩
  have h1 := pow_ne_zero 3 ha
  have h2' := mul_ne_zero h2 h1
  have h3' := mul_ne_zero h3 h1
  rcases same_or_zero hx with rfl|rfl <;> rcases same_or_zero hy with rfl|rfl <;>
    rcases same_or_zero hz with rfl|rfl
  · exact ⟨rfl,rfl,rfl⟩
  · exact False.elim (h1 (by linear_combination hf))
  · exact False.elim (h1 (by linear_combination hf))
  · exact False.elim (h2' (by linear_combination hf))
  · exact False.elim (h1 (by linear_combination hf))
  · exact False.elim (h2' (by linear_combination hf))
  · exact False.elim (h2' (by linear_combination hf))
  · exact False.elim (h3' (by linear_combination hf))
end

variable {v u x y : Vec} {d q : ℕ} {k n : ℤ}

def quad (v : Vec) := dot v v
def fourth (x : Vec) := x 0^4+x 1^4+x 2^4

theorem positive (nv : v ≠ 0) : 0 < quad v := by
  have sum : 0 ≤ v 0*v 0 + v 1*v 1 + v 2*v 2 := by
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  unfold quad dot
  by_contra! low
  apply nv
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem quad_limit (v : Vec) : quad v ≤ 3*sz v^2 := by
  exact (le_abs_self _).trans ((dot_size v v).trans_eq (by ring))

theorem quad_congr (h : Mesh.congr d v u) : (d:ℤ) ∣ quad v-quad u := by
  convert dvd_add (h.pairing v) (h.pairing u) using 1 <;> try rfl
  simp [quad,dot]
  ring

theorem quartic_test (h : Mesh.congr d v (k • Grad x)) (hf : (d:ℤ) ∣ fourth x)
    (nv : v ≠ 0) : (d:ℤ) ∣ quad v ∧ (d:ℤ) ≤ 3*sz v^2 := by
  have hz : quad (k • Grad x) = k^2*fourth x := by simp [quad,dot,fourth,Grad]; ring
  have ht := quad_congr h
  rw [hz] at ht
  have hv := (dvd_sub_left (dvd_mul_of_dvd_right hf (k^2))).mp ht
  exact ⟨hv,(Int.le_of_dvd (positive nv) hv).trans (quad_limit v)⟩

theorem auxiliary_test (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (k • Grad x))
    (ha : Mesh.congr d v ![1,0,0]) (hj : ¬ (d:ℤ) ∣ y 0 - x 0) :
    (q:ℤ)^2 ≤ 6*sz v*max (sz x) (sz y) := by
  have hz : dot v y-dot v x ≠ 0 := by
    intro e
    apply hj
    have had := dvd_sub (ha.pairing x) (ha.pairing y)
    have eq : (dot x v-dot x ![1,0,0])-(dot y v-dot y ![1,0,0]) =
        y 0-x 0-(dot v y-dot v x) := by simp [dot]; ring
    rwa [eq,e,sub_zero] at had
  have h := scalar_modulus hq h3 hx hy hxy hv
  calc
    _ ≤ |dot v y-dot v x| := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs ..).mpr h)
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add (dot_size v y) (dot_size v x)
    _ ≤ _ := by
      have z := sz_nonneg v
      nlinarith [le_max_left (sz x) (sz y),le_max_right (sz x) (sz y)]

#print axioms transversal
#print axioms positive
#print axioms quad_limit
#print axioms quad_congr
#print axioms quartic_test
#print axioms auxiliary_test
end ThreeCubesResearch.FX.Quartic
