import Dec30QCLineCoeff

/-! A coefficient gap forced by vanishing on every nonzero field element. -/
namespace ThreeCubesResearch.QC

namespace Line
open Polynomial

variable {p m : ℕ} [Fact p.Prime]

theorem char_degree {F : (ZMod p)[X]} (hf : F.natDegree≤1) (u : ZMod p) :
    (charpoly m u F).natDegree≤2*m := by
  refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le ?_ ((natDegree_C_mul_le ..).trans ?_))) ?_)
  · rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ hf).trans (le_of_eq (mul_one _))
  · rw [natDegree_pow]
    have e := Nat.mul_le_mul_left m hf
    omega
  · rw [natDegree_C]
    omega

theorem avoid_degree (p : ℕ) [Fact p.Prime] : (avoid p).natDegree≤3 := by
  unfold avoid
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_C_mul_le ..).trans (by simp)
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · simp

theorem full_degree (u v : ZMod p) :
    (windows m u v * avoid p).natDegree≤4*m+3 := by
  apply (natDegree_mul_le ..).trans
  refine Nat.add_le_add ?_ (avoid_degree p)
  apply (natDegree_mul_le ..).trans
  rw [show 4*m=2*m+2*m by omega]
  refine Nat.add_le_add (char_degree ?_ v) (char_degree (by simp) u)
  rw [← C_1,natDegree_X_add_C]

theorem full_div {F : (ZMod p)[X]} (h : ∀ t : ZMod p, t ≠ 0 → eval t F=0) :
    (X^p-X) ∣ F*X := by
  let d : (ZMod p)[X] := X^p-X
  have hd : d.natDegree=p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out : p.Prime).one_lt
  have eq : F*X % d=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro x
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      by_cases hx : x=0
      · simp [d,hx,ZMod.pow_card]
      · simp [d,h x hx,ZMod.pow_card]
    · rw [ZMod.card]
      have hp : d.natDegree≠0 := hd.symm ▸ (Fact.out : p.Prime).ne_zero
      exact (natDegree_mod_lt _ hp).trans_eq hd
  rw [EuclideanDomain.mod_eq_sub_mul_div] at eq
  exact ⟨F*X/d,sub_eq_zero.mp eq⟩

theorem gap {F : (ZMod p)[X]} (h : ∀ t : ZMod p, t≠0 → eval t F=0)
    {j : ℕ} (hj₀ : 0<j) (hj : j+1<p) (hd : F.natDegree<j+p-1) : F.coeff j=0 := by
  obtain ⟨g,e⟩ := full_div h
  have hg : g.natDegree < j := by
    by_cases hz : g=0
    · simp [hz,hj₀]
    have h₁ : 1<p := (Fact.out : p.Prime).one_lt
    have ha : (F*X).natDegree≤F.natDegree+X.natDegree := natDegree_mul_le
    rw [e,natDegree_mul (FiniteField.X_pow_card_sub_X_ne_zero _ h₁) hz,
       FiniteField.X_pow_card_sub_X_natDegree_eq _ h₁,natDegree_X] at ha
    omega
  rw [←coeff_mul_X F j,e,sub_mul,coeff_sub,coeff_X_pow_mul',if_neg (by omega),
    coeff_X_mul,coeff_eq_zero_of_natDegree_lt hg]
  simp

#print axioms gap

end Line

end ThreeCubesResearch.QC
