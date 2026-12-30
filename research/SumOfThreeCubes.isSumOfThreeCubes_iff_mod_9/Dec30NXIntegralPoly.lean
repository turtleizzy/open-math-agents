import Dec30NXTruncate

/-! Evaluating a rational polynomial of total degree at most D at Z/c and 1/c has bounded denominator after multiplication by c^D. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

def Cleared (D : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ A : ℤ, 0<A ∧ ∀ Z c : ℤ, 0<c → ∃ k : ℤ,
    (k:ℝ)=A*((c:ℝ)^D*f ((Z:ℝ)/c) (1/c))

namespace Cleared

variable {D : ℕ} {f g : ℝ → ℝ → ℝ}

theorem zero : Cleared D (fun _ _ => 0) := by
  exact ⟨1,by decide,fun _ _ _ => ⟨0,by simp⟩⟩

theorem add (hf : Cleared D f) (hg : Cleared D g) :
    Cleared D (fun x w => f x w+g x w) := by
  obtain ⟨A,ha,hk⟩ := hf
  obtain ⟨B,hb,hl⟩ := hg
  refine ⟨A*B,mul_pos ha hb,?_⟩
  intro Z c hc
  obtain ⟨k,h⟩ := hk Z c hc
  obtain ⟨l,i⟩ := hl Z c hc
  refine ⟨B*k+A*l,?_⟩
  push_cast
  rw [h,i]
  ring

theorem sum {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ s, Cleared D (p i)) :
    Cleared D (fun x w => ∑ i ∈ s, p i x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (D:=D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem term (i j : ℕ) (u : ℚ) (h : D < i+j → u=0) :
    Cleared D (fun x w => (u:ℝ)*w^j*x^i) := by
  by_cases hi : D < i+j
  · simp only [h hi,Rat.cast_zero,zero_mul]
    exact zero
  have hden := u.den_pos
  refine ⟨u.den,by positivity,?_⟩
  intro Z c hc
  refine ⟨u.num*Z^i*c^(D-(i+j)),?_⟩
  push_cast
  rw [show (c:ℝ)^D=(c:ℝ)^(D-(i+j))*((c:ℝ)^i*(c:ℝ)^j) by
    rw [←pow_add,←pow_add,Nat.sub_add_cancel (by omega : i+j≤D)]]
  rw [Rat.cast_def,div_pow,div_pow]
  field_simp
  ring

end Cleared

theorem poly_cleared (D : ℕ) (P : ℕ → ℚ[X])
    (h : ∀ i<5, ∀ j≤D, D < i+j → (P i).coeff j=0) :
    Cleared D (poly D P) := by
  unfold poly
  simp_rw [Finset.sum_mul]
  refine Cleared.sum (p:=fun i x w => ∑ j ∈ Finset.range (D+1),
    ((P i).coeff j:ℝ)*w^j*x^i) _ ?_
  intro i hi
  refine Cleared.sum (p:=fun j x w => ((P i).coeff j:ℝ)*w^j*x^i) _ ?_
  intro j hj
  exact Cleared.term i j _ (h i (Finset.mem_range.mp hi) j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

#print axioms Cleared.term
#print axioms poly_cleared
end Root.Runge

end ThreeCubesResearch.NX
