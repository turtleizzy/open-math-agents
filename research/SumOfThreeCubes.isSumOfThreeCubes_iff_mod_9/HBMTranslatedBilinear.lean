import HBMTranslatedFourier
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The finite Fourier/energy step from (5.2) to (5.3) of Heath-Brown--Moroz.
The fixed auxiliary congruence modulus is kept as a finite lift type. -/
namespace ThreeCubesResearch.HBMTranslatedBilinear
open HBMTranslatedFourier SplitPrimeFourier Finset ZMod AddChar
abbrev Triple (n : ℕ) := (ZMod n×ZMod n)×ZMod n

private def dot3 {n : ℕ} (w v : Triple n) : ZMod n := dot w.1 v.1+w.2*v.2

theorem orth3 {n : ℕ} [NeZero n] (w : Triple n) :
    (∑ v : Triple n,stdAddChar (dot3 w v))=if w=0 then (n:ℂ)^3 else 0 := by
  obtain ⟨w,z⟩ := w
  have ex (v : Plane n) : dot w v=dot v w := by dsimp [dot]; ring
  rw [Fintype.sum_prod_type]
  simp only [dot3,map_add_eq_mul,←mul_sum,←sum_mul]
  simp_rw [ex,mul_comm z _,plane_orthogonality,orth]
  by_cases a : w=0 <;> by_cases b : z=0 <;> simp [a,b,Prod.ext_iff,pow_succ]

/-- The complete character sum in the third free variable, after the other
two residue vectors have been fixed. No assumption on their phases beyond
the usual modulus-one bound is needed. -/
theorem phase_bound {n : ℕ} [NeZero n] {ι : Type*} (S : Finset ι)
    (phase : ι → ℂ) (unit : ∀ i ∈ S,‖phase i‖≤1) (w : Triple n) :
    ‖∑ i ∈ S,∑ v : Triple n,phase i*stdAddChar (dot3 w v)‖≤
      if w=0 then (S.card:ℝ)*n^3 else 0 := by
  simp_rw [←mul_sum,orth3]
  by_cases zero : w=0
  · rw [if_pos zero]
    calc
      _ ≤ ∑ i ∈ S,‖phase i*(n:ℂ)^3‖ := norm_sum_le ..
      _ ≤ ∑ _i ∈ S,(n:ℝ)^3 := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,Complex.norm_natCast]
        simpa using mul_le_mul_of_nonneg_right (unit i hi) (by positivity : 0≤(n:ℝ)^3)
      _ = _ := by simp [zero]
  · simp [zero]

/-- A fixed unit induces a permutation on reduced frequencies. Each reduced
vector has exactly card J lifts. Counting both fibers gives the bound
before (5.3), including its explicit dependence on the fixed modulus. -/
theorem permutation_energy {V J Λ : Type*} [Fintype V] [Fintype J] [Fintype Λ]
    (e : Λ → Equiv.Perm V) (A B : V → J → ℝ) :
    2*(∑ l : Λ, ∑ v : V,∑ i : J,∑ j : J, A (e l v) i * B v j) ≤
      (Fintype.card Λ:ℝ)*(Fintype.card J:ℝ)*
      ((∑ v : V,∑ i : J,(A v i)^2)+(∑ v : V,∑ j : J,(B v j)^2)) := by
  classical
  have each (l : Λ) :
      2*(∑ v : V,∑ i : J,∑ j : J,A (e l v) i*B v j)≤
        (Fintype.card J:ℝ)*((∑ v : V,∑ i : J,(A v i)^2)+(∑ v : V,∑ j : J,(B v j)^2)) := by
    simp_rw [mul_sum]
    calc
      _ ≤ ∑ v : V,∑ i : J,∑ j : J,((A (e l v) i)^2+(B v j)^2) := by
        apply sum_le_sum
        intro v _
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        nlinarith [sq_nonneg (A (e l v) i-B v j)]
      _ = _ := by
        simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
        rw [show (∑ v : V,∑ i : J,A (e l v) i^2)=(∑ v : V,∑ i : J,A v i^2) from
          Fintype.sum_equiv (e l) _ _ (fun _ => rfl)]
        ring
  rw [mul_sum]
  calc
    _ ≤ ∑ _l : Λ,(Fintype.card J:ℝ)*((∑ v : V,∑ i : J,(A v i)^2)+(∑ v : V,∑ j : J,(B v j)^2)) :=
      sum_le_sum (fun l _ => each l)
    _ = _ := by simp [mul_assoc]

/-- Second-moment estimate for the supported coefficient after orthogonality in
(5.2). A kernel of size K and an arbitrary lift set of size J are allowed. -/
theorem supported_energy {V J Λ : Type*} [Fintype V] [Fintype J] [Fintype Λ]
    (e : Λ → Equiv.Perm V) (A B : V → J → ℂ) (K : ℝ) (hK : 0≤K)
    (coeff : Λ → V → V → J → J → ℂ)
    (off : ∀ l x y i j, x≠e l y → coeff l x y i j=0)
    (size : ∀ l y i j, ‖coeff l (e l y) y i j‖≤K) :
    2*‖∑ l : Λ,∑ y : V,∑ i : J,∑ j : J,∑ x : V,coeff l x y i j*A x i*B y j‖ ≤
      K*(Fintype.card Λ:ℝ)*(Fintype.card J:ℝ)*
      ((∑ v : V,∑ i : J,‖A v i‖^2)+(∑ v : V,∑ j : J,‖B v j‖^2)) := by
  classical
  have collapse (l : Λ) (y : V) (i j : J) :
      (∑ x : V,coeff l x y i j*A x i*B y j)=coeff l (e l y) y i j*A (e l y) i*B y j := by
    apply Fintype.sum_eq_single (e l y)
    intro x hx
    simp [off _ _ _ _ _ hx]
  simp_rw [collapse]
  let terms (l : Λ) (v : V) (i j : J) := coeff l (e l v) v i j*A (e l v) i*B v j
  have bound : ‖∑ l : Λ,∑ v : V,∑ i : J,∑ j : J,terms l v i j‖≤
      ∑ l : Λ,∑ v : V,∑ i : J,∑ j : J,K*(‖A (e l v) i‖*‖B v j‖) := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro l _
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro v _
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i _
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j _
    simp only [terms,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (size l v i j) (by positivity)
  simp_rw [←mul_sum] at bound
  have energy := permutation_energy e (fun v i => ‖A v i‖) (fun v i => ‖B v i‖)
  simp_rw [←mul_sum] at energy
  apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)).trans
  convert mul_le_mul_of_nonneg_left energy hK using 1 <;> ring

/-- Normalization in (5.2) gives the inverse-square modulus factor in (5.3).
Here c is the fixed auxiliary modulus, and J describes the three lifted
coordinates, so card J=c³. -/
theorem inverse_square {n c : ℕ} [NeZero n] [NeZero c] {J : Type*} [Fintype J]
    (lifts : Fintype.card J=c^3) (A B : Triple n → J → ℂ)
    (coeff : (ZMod n)ˣ → Triple n → Triple n → J → J → ℂ)
    (off : ∀ l x y i j, x≠l • y → coeff l x y i j=0)
    (size : ∀ l y i j, ‖coeff l (l • y) y i j‖≤(c:ℝ)^6*(n:ℝ)^3) :
    ‖∑ l : (ZMod n)ˣ,∑ y : Triple n,∑ i : J,∑ j : J,∑ x : Triple n,coeff l x y i j*A x i*B y j‖ /
        ((n:ℝ)*c)^6 ≤ (c:ℝ)^3/(2*(n:ℝ)^2)*
          ((∑ v : Triple n,∑ i : J,‖A v i‖^2)+(∑ v : Triple n,∑ j : J,‖B v j‖^2)) := by
  let e (l : (ZMod n)ˣ) : Equiv.Perm (Triple n) := MulAction.toPerm l
  let E := (∑ v : Triple n,∑ i : J,‖A v i‖^2)+(∑ v : Triple n,∑ j : J,‖B v j‖^2)
  have dim : (Fintype.card J:ℝ)=(c:ℝ)^3 := by exact_mod_cast lifts
  have count : Fintype.card (ZMod n)ˣ≤n := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (fun u : (ZMod n)ˣ => (u:ZMod n)) Units.val_injective
  have countR : (Fintype.card (ZMod n)ˣ:ℝ)≤n := by exact_mod_cast count
  have Epos : 0≤E := by dsimp only [E]; positivity
  have en := supported_energy e A B ((c:ℝ)^6*(n:ℝ)^3) (by positivity) coeff off size
  rw [dim] at en
  have upper : 2*‖∑ l : (ZMod n)ˣ,∑ y : Triple n,∑ i : J,∑ j : J,∑ x : Triple n,coeff l x y i j*A x i*B y j‖ ≤
        (c:ℝ)^6*(n:ℝ)^3*n*c^3*E := en.trans (by dsimp only [E]; gcongr)
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hc : (0:ℝ)<c := by exact_mod_cast NeZero.pos c
  rw [div_le_iff₀ (by positivity)]
  change _≤(c:ℝ)^3/(2*(n:ℝ)^2)*E*((n:ℝ)*c)^6
  rw [show (c:ℝ)^3/(2*(n:ℝ)^2)*E*((n:ℝ)*c)^6=((c:ℝ)^6*(n:ℝ)^3*n*c^3*E)/2 by field_simp]
  linarith

/-- The exact coefficient entering (5.2) after the two small residue
vectors are fixed. The number of admissible pairs is at most c⁶. -/
noncomputable def completed {n : ℕ} [NeZero n] {ι : Type*}
    (S : Finset ι) (phase : ι → ℂ) (w : Triple n) : ℂ :=
  ∑ i ∈ S,∑ v : Triple n,phase i*stdAddChar (dot3 w v)

theorem completed_inverse_square {n c : ℕ} [NeZero n] [NeZero c] {ι J : Type*} [Fintype J]
    (lifts : Fintype.card J=c^3) (A B : Triple n → J → ℂ)
    (allowed : (ZMod n)ˣ → Triple n → Triple n → J → J → Finset ι)
    (phase : (ZMod n)ˣ → Triple n → Triple n → J → J → ι → ℂ)
    (size : ∀ l x y i j,(allowed l x y i j).card≤c^6)
    (unit : ∀ l x y i j,∀ z ∈ allowed l x y i j, ‖phase l x y i j z‖≤1) :
    let coeff l x y i j := completed (allowed l x y i j) (phase l x y i j) (x-l • y)
    ‖∑ l : (ZMod n)ˣ,∑ y : Triple n,∑ i : J,∑ j : J,∑ x : Triple n,coeff l x y i j*A x i*B y j‖ /
        ((n:ℝ)*c)^6 ≤ (c:ℝ)^3/(2*(n:ℝ)^2)*
          ((∑ v : Triple n,∑ i : J,‖A v i‖^2)+(∑ v : Triple n,∑ j : J,‖B v j‖^2)) := by
  apply inverse_square lifts
  · intro l x y i j ne
    have bound := phase_bound (allowed l x y i j) (phase l x y i j) (unit l x y i j) (x-l • y)
    rw [if_neg (sub_ne_zero.2 ne)] at bound
    exact norm_le_zero_iff.1 bound
  · intro l y i j
    have bound := phase_bound (allowed l (l • y) y i j) (phase l (l • y) y i j)
      (unit l (l • y) y i j) (l • y-l • y)
    rw [if_pos (sub_self _)] at bound
    apply bound.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size l (l • y) y i j) (by positivity)

#print axioms completed_inverse_square
#print axioms inverse_square
#print axioms supported_energy
#print axioms orth3
#print axioms phase_bound
#print axioms permutation_energy
end ThreeCubesResearch.HBMTranslatedBilinear
