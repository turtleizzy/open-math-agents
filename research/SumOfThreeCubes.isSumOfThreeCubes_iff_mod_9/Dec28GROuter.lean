import Dec28GRScalar
import Dec27IDFace

/-!
Algebra at the next shifted radius and the short-root argument.
The passage to these residue equations is on paper.
-/

namespace ThreeCubesResearch.GRArtin
open Polynomial

variable {K : Type*} [Field K] {A P W : K[X]} {b : K}

theorem outer_sum (ha : A.coeff 27≠0) (hp : P.coeff 27=0)
    (e : A^2*P-P^3=0) : P=0 := by
  have h : (A-P)*(A+P)*P=0 := by linear_combination e
  rcases mul_eq_zero.mp h with t|t
  · exfalso
    apply ha
    rcases mul_eq_zero.mp t with s|s
    · rw [sub_eq_zero.mp s,hp]
    · rw [eq_neg_of_add_eq_zero_left s,coeff_neg,hp,neg_zero]
  exact t

theorem angular (F G : ℕ → K) (i j : ℕ → K) (d : K)
    (h₁ : ∀ k, G k= -F k) (h₂ : ∀ k, F k≠0 → i k-j k=d) (k : ℕ) :
    i k*F k+j k*G k=d*F k := by
  rw [h₁]
  by_cases hb : F k=0
  · simp [hb]
  linear_combination F k*h₂ k hb

theorem outer_scale {p : ℤ} (hp : 14≤p) (hc : p%9=5) :
    ∃ m : ℤ, 0≤ m ∧ 2*p-1=9*(3+2*m) := by
  exact ⟨(p-14)/9,by omega,by omega⟩

theorem exposure {j : ℤ} (h : j<54) (w : 27≤j)
    (m : 3∣j) (o : ¬2∣j) :
    j=27 ∨ j=33 ∨ j=39 ∨ j=45 ∨ j=51 := by omega

theorem short_radius {r t : ℚ} (h : r≤12) (hc : 0<t) (hr : 3/4≤r*t) :
    1/6< min (3*t) (1/2+t) := by
  have h₁ := mul_le_mul_of_nonneg_right h hc.le
  exact lt_min (by linarith) (by linarith)

variable [CharP K 3]

theorem no_root_disc (hb : b≠0) (ha : 0<A.natDegree)
    (e : A^2+W^3+C b*W=0) : False := by
  have hc : C (1:K)*A^2=C (-1:K)*W^3+C (-b)*W+C (0:K)*X+C (0:K) := by
    simp only [map_one,map_neg,map_zero,one_mul,zero_mul,add_zero]
    linear_combination e
  exact ha.ne' (IDFace.constant one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (Or.inl (neg_ne_zero.mpr hb)) hc)

#print axioms outer_sum
#print axioms angular
#print axioms outer_scale
#print axioms exposure
#print axioms short_radius
#print axioms no_root_disc

end ThreeCubesResearch.GRArtin
