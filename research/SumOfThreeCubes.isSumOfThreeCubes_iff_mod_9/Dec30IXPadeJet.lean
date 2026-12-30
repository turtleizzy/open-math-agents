import Mathlib

/-! A Padé gap for the powers of X in a polynomial syzygy. -/
namespace ThreeCubesResearch.IX.Pade

open Polynomial
variable {K : Type*} [Field K]

/-- Size m corresponds to 2m conditions. -/
def Defect (A B : K[X]) (m : ℕ) : Prop :=
  ∃ U V : K[X], (U ≠ 0 ∨ V ≠ 0) ∧ max U.natDegree V.natDegree < m ∧
    X^(2*m) ∣ A*U+B*V

private theorem shave {g f : K[X]} {n m : ℕ} (hg : g ≠ 0)
    (hf : X^m ∣ g*f) (hm : n+g.natDegree ≤ m) : X^n ∣ f := by
  by_cases h : f = 0
  · simp [h]
  have h1 : m ≤ rootMultiplicity 0 (g*f) := by
    rw [le_rootMultiplicity_iff (mul_ne_zero hg h)]
    simpa using hf
  rw [rootMultiplicity_mul (mul_ne_zero hg h)] at h1
  have h2 : rootMultiplicity 0 g ≤ g.natDegree := by
    have h3 := natDegree_le_of_dvd ((le_rootMultiplicity_iff hg).mp
      (le_refl (rootMultiplicity 0 g))) hg
    simpa using h3
  have h4 : n ≤ rootMultiplicity 0 f := by omega
  simpa using (le_rootMultiplicity_iff h).mp h4

private theorem mul_max {g U V : K[X]} (hg : g ≠ 0) (hu : U ≠ 0 ∨ V ≠ 0) :
    max (g*U).natDegree (g*V).natDegree =
      g.natDegree + max U.natDegree V.natDegree := by
  by_cases hU : U = 0
  · have hV := hu.resolve_left (not_not.mpr hU)
    rw [hU,natDegree_mul hg hV]
    simp
  rw [natDegree_mul hg hU]
  by_cases hV : V = 0
  · rw [hV]
    simp
  rw [natDegree_mul hg hV,add_max]

theorem primitive {A B : K[X]} {r : ℕ} (hr : Defect A B r) :
    ∃ U V : K[X], IsCoprime U V ∧ max U.natDegree V.natDegree < r ∧
      X^(r+max U.natDegree V.natDegree+1) ∣ A*U+B*V := by
  obtain ⟨u,v,hu,hd,hf⟩ := hr
  let g := IsBezout.gcd u v
  obtain ⟨U,hU⟩ := IsBezout.gcd_dvd_left u v
  obtain ⟨V,hV⟩ := IsBezout.gcd_dvd_right u v
  obtain ⟨a,b,h⟩ := IsBezout.gcd_eq_sum u v
  change u = g*U at hU
  change v = g*V at hV
  change a*u+b*v=g at h
  rw [hU,hV] at h hu hd hf
  have hg : g ≠ 0 := by intro he; simp [he] at hu
  have huv : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! h'
    simp [h'.1,h'.2] at hu
  rw [mul_max hg huv] at hd
  refine ⟨U,V,⟨a,b,?_⟩,by omega,shave hg ?_ (m:=2*r) (by omega)⟩
  · apply mul_left_cancel₀ hg
    linear_combination h
  convert hf using 1
  ring

theorem extend {A B U V : K[X]} {m : ℕ}
    (hb : B.coeff 0 ≠ 0) (hp : IsCoprime U V)
    (hd : max U.natDegree V.natDegree ≤ m)
    (hf : X^(m+max U.natDegree V.natDegree+1) ∣ A*U+B*V)
    (hm : Defect A B (m+1)) :
    X^(m+1+max U.natDegree V.natDegree+1) ∣ A*U+B*V := by
  obtain ⟨u,v,hu,hd',hf'⟩ := hm
  let d := max U.natDegree V.natDegree
  have hcop : IsCoprime X B := irreducible_X.coprime_iff_not_dvd.mpr
    (by simpa [X_dvd_iff] using hb)
  have hdet : U*v-u*V=0 := by
    have h1 : X^(m+d+1) ∣ A*u+B*v :=
      dvd_trans (pow_dvd_pow _ (by dsimp [d];omega)) hf'
    have h2 : (X : K[X])^(m+d+1) ∣ U*v-u*V := by
      apply hcop.pow_left.dvd_of_dvd_mul_left
      rw [show B*(U*v-u*V)=U*(A*u+B*v)-u*(A*U+B*V) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hf _)
    apply eq_zero_of_dvd_of_natDegree_lt h2
    rw [natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt natDegree_mul_le
      dsimp [d];omega
    · apply lt_of_le_of_lt natDegree_mul_le
      dsimp [d];omega
  obtain ⟨a,b,h⟩ := hp
  let g := a*u+b*v
  have hU : u = g*U := by dsimp [g]; linear_combination -u*h-b*hdet
  have hV : v = g*V := by dsimp [g]; linear_combination -v*h+a*hdet
  rw [hU,hV] at hu hd' hf'
  have hg : g ≠ 0 := by intro he; simp [he] at hu
  have huv : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! h'
    simp [h'.1,h'.2] at hu
  rw [mul_max hg huv] at hd'
  refine shave hg (m:=2*(m+1)) ?_ (by omega)
  convert hf' using 1
  ring

/-- A consecutive interval of singular jets gives one coprime relation
of small degree and long contact. -/
theorem jump {A B : K[X]} {r M : ℕ}
    (hb : B.coeff 0 ≠ 0) (hr : r ≤ M)
    (h : ∀ m, r ≤ m → m ≤ M → Defect A B m) :
    ∃ U V : K[X], IsCoprime U V ∧ max U.natDegree V.natDegree < r ∧
      X^(M+max U.natDegree V.natDegree+1) ∣ A*U+B*V := by
  obtain ⟨U,V,hp,hd,hf⟩ := primitive (h r le_rfl hr)
  refine ⟨U,V,hp,hd,?_⟩
  induction M,hr using Nat.le_induction with
  | base => exact hf
  | succ m hm ih =>
    exact extend hb hp (by omega) (ih (fun k hk hk' => h k hk (by omega)))
      (h (m+1) (by omega) le_rfl)

#print axioms primitive
#print axioms extend
#print axioms jump

end ThreeCubesResearch.IX.Pade
