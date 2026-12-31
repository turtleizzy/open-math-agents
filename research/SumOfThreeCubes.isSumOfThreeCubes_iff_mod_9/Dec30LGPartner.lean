import Dec30LGMinor

/-! A vector missing the next dyadic condition generates the entire finite quotient in the plane. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


structure Clear (N G : Vec) (q₀ : ℤ) (k : ℕ) : Prop where
  nz : q₀ ≠ 0
  norm : HasOdd N
  grad : HasOdd G
  level : ∃ c : ℤ, ¬2 ∣ c ∧ q₀*2^k ∣ c*dot N G

theorem Clear.test (u : Clear N G q₀ k) : (2:ℤ)^k ∣ dot N G := by
  obtain ⟨a,x,e⟩ := u.level
  exact Int.prime_two.pow_dvd_of_dvd_mul_left _ x ((dvd_mul_left _ q₀).trans e)

theorem Clear.remainder (u : Clear N G q₀ k) (d : dot N (a • G+q₀ • X)=0) :
    (2:ℤ)^k ∣ dot N X := by
  obtain ⟨c,t,e⟩ := u.level
  apply Int.prime_two.pow_dvd_of_dvd_mul_left _ t
  apply (mul_dvd_mul_iff_left u.nz).mp
  rw [show q₀*(c*dot N X)=(-a)*(c*dot N G) by
    simp [dot] at d ⊢;linear_combination c*d]
  exact dvd_mul_of_dvd_right e _

theorem Clear.partner (u : Clear N G q₀ k) (p : 0 < k) (x : Slice N G q₀ X)
    (z : ¬Slice N G (q₀*2) X) (w : Slice N G q₀ W) :
    ∃ f : ℤ, ∃ U, Slice N G (q₀*2^k) U ∧ W=f • X+U := by
  obtain ⟨i,v⟩ := u.norm
  obtain ⟨⟨a,Y,rfl⟩,o⟩ := x
  obtain ⟨⟨c,Z,rfl⟩,s⟩ := w
  have y := u.remainder o
  have y' := u.remainder s
  have d := dvd_pow_self (2:ℤ) p.ne'
  have r : ¬(2:ℤ) ∣ cross Y G i := by
    intro m
    apply z
    apply Slice.refine (R:=Y) rfl o
    simpa using one_minor (k:=1) u.grad v (by simpa using d.trans y)
      (by simpa using d.trans u.test) (by simpa using m)
  obtain ⟨f,l⟩ := odd_amplify r k (cross Z G i)
  let R := Z-f • Y
  have n : (2:ℤ)^k ∣ dot N R := by
    rw [show dot N R=dot N Z-f*dot N Y by simp [R,dot];ring]
    exact dvd_sub y' (dvd_mul_of_dvd_right y _)
  have m : (2:ℤ)^k ∣ cross R G i := by
    rw [show cross R G i=cross Z G i-f*cross Y G i by
      fin_cases i <;> simp [R,cross] <;> ring]
    exact l
  let U := (c • G+q₀ • Z)-f • (a • G+q₀ • Y)
  have e : U=(c-f*a) • G+q₀ • R := by funext j;simp [U,R];ring
  have h : dot N U=0 := by
    simp [dot,U] at o s ⊢
    linear_combination s-f*o
  exact ⟨f,U,Slice.refine e h (one_minor u.grad v n u.test m),by unfold U;abel⟩

#print axioms Clear.partner

end
end ThreeCubesResearch.LG
