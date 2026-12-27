import Dec27MxPrimitive

/-! Unbounded split norms in one unit class. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {n D t T L m b u : ℤ}

theorem aux_nonzero (hD : 1 < D) (hn : |n|≤D) : (D^3-n)*(D^3+n)≠0 := by
  have h : D<D^3 := by
    simpa using pow_lt_pow_right₀ hD (show 1<3 by decide)
  have := le_abs_self n
  have := neg_le_abs n
  exact mul_ne_zero (by omega) (by omega)

theorem large_norm (hD : 1 < D) (n : ℤ) (B : ℤ) (ht : 2* |B|+D+1<T) :
    B < realPart n D T^2-realPart n D T*imagPart D T+imagPart D T^2 := by
  have hB := abs_nonneg B
  have h : T ≤ imagPart D T := by
    unfold imagPart
    have et : 0 ≤ T := by omega
    have hd : 0 ≤ 3*T := by omega
    exact le_trans (by omega : T ≤ 3*T) (le_trans
      (le_mul_of_one_le_right hd (by omega : 1≤D))
      (le_mul_of_one_le_right (by positivity) (by omega : 1≤T-D)))
  have h1 : 2*B < T := by have := le_abs_self B;omega
  have h2 := pow_le_pow_right₀ (by omega : 1 ≤ imagPart D T) (by decide : 1≤2)
  rw [pow_one] at h2
  nlinarith [sq_nonneg (realPart n D T-imagPart D T),sq_nonneg (realPart n D T)]

theorem supply_norms (hD : 1 < D) (hn : |n|≤D) (h2 : 2∣D) (h3 : 3∣D) :
    ∃ v : ℤ, IsCoprime D v ∧ ∀ B : ℤ, ∃ R : ℤ, B < R ∧ R≡v [ZMOD D] ∧
      Splitting n R ∧ ∃ A C : ℤ, IsCoprime A C ∧ R=A^2-A*C+C^2 := by
  have nd : D≠0 := by omega
  obtain ⟨t,ct⟩ := seed n nd
  obtain ⟨a,g,e,sa,cg⟩ := part D (aux_nonzero hD hn)
  have ng : g≠0 := right_ne_zero_of_mul
    (show a*g≠0 by rw [←e];exact aux_nonzero hD hn)
  obtain ⟨x,ex,eg⟩ := crt cg t (2*D)
  refine ⟨(t^3-n)^2,ct.pow_right,?_⟩
  intro B
  obtain ⟨T,hT,_,dt⟩ := choose_a (N:=1) one_ne_zero (mul_ne_zero nd ng)
    ⟨1,0,by ring⟩ (z:=1) ⟨0,1,by ring⟩ (-x) (2* |B|+D+1)
  have eq : T ≡ x [ZMOD D*g] :=
    (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using dt) : x ≡ T [ZMOD D*g]).symm
  obtain ⟨_,ha,ev⟩ := preserve ct ((eq.of_dvd (dvd_mul_right _ _)).trans ex)
  have cu := primitive h2 h3 ha e sa cg ((eq.of_dvd (dvd_mul_left _ _)).trans eg)
  have c3 := coprime_factor (coprime_mod ev ct.pow_right) h3
  exact ⟨_,large_norm hD n B hT,ev,split_factor rfl rfl rfl cu c3,_,_,cu,rfl⟩

#print axioms supply_norms
end ThreeCubesResearch.GUCone.Approx.Fixed
