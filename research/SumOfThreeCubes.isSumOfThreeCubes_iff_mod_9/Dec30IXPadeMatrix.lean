import Dec30IXPadeJet

/-! The square matrix for a pair of polynomial Taylor expansions. -/
namespace ThreeCubesResearch.IX.Pade

open Polynomial Matrix
variable {K : Type*} [Field K]

def row {m : ℕ} : Fin m ⊕ Fin m → ℕ :=
  Sum.elim Fin.val (fun i => m+i.val)

noncomputable def jet (A B : K[X]) (m : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.of (fun i j => Sum.elim
    (fun j : Fin m => (A*X^j.val).coeff (row i))
    (fun j : Fin m => (B*X^j.val).coeff (row i)) j)

noncomputable def pol {m : ℕ} (c : Fin m → K) : K[X] :=
  ∑ i, C (c i)*X^i.val

theorem deg_pol {m : ℕ} (hm : 0 < m) (c : Fin m → K) :
    (pol c).natDegree < m := by
  have h1 : (pol c).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans natDegree_mul_le
    rw [natDegree_C,natDegree_X_pow]
    omega
  omega

theorem pol_coeff {m : ℕ} (c : Fin m → K) (i : Fin m) :
    (pol c).coeff i.val = c i := by
  rw [pol,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : i.val ≠ j.val := fun h' => hj (Fin.ext h'.symm)
    simp [h]
  · simp

theorem times_pol {m : ℕ} (A : K[X]) (c : Fin m → K) (i : ℕ) :
    (A*pol c).coeff i = ∑ j, (A*X^j.val).coeff i*c (j : Fin m) := by
  rw [pol,Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [show A * (C (c j) * X ^ j.val) = C (c j) * (A*X^j.val) by ring,
      coeff_C_mul,mul_comm]

theorem apply_jet {m : ℕ} (A B : K[X]) (c : Fin m ⊕ Fin m → K)
    (i : Fin m ⊕ Fin m) :
    (jet A B m *ᵥ c) i =
      (A*pol (fun j => c (.inl j))+B*pol (fun j => c (.inr j))).coeff (row i) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,coeff_add,times_pol,times_pol]
  rfl

theorem singular {m : ℕ} {A B : K[X]} (hm : 0 < m)
    (h : (jet A B m).det = 0) : Defect A B m := by
  obtain ⟨c,hc,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let U := pol (fun j => c (.inl j))
  let V := pol (fun j => c (.inr j))
  refine ⟨U,V,?_,max_lt (deg_pol hm _) (deg_pol hm _),?_⟩
  · by_contra! hh
    apply hc
    funext i
    cases i with
    | inl j =>
      have hs : U.coeff j.val = c (.inl j) := pol_coeff _ _
      rw [hh.1,coeff_zero] at hs
      exact hs.symm
    | inr j =>
      have hs : V.coeff j.val = c (.inr j) := pol_coeff _ _
      rw [hh.2,coeff_zero] at hs
      exact hs.symm
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hs : ∃ i : Fin m ⊕ Fin m, row i = j := by
    by_cases hj' : j < m
    · exact ⟨.inl ⟨j,hj'⟩,rfl⟩
    refine ⟨.inr ⟨j-m,by omega⟩,?_⟩
    change m + (j-m) = j
    omega
  obtain ⟨i,rfl⟩ := hs
  have hu := apply_jet A B c i
  rw [hzero] at hu
  exact hu.symm

theorem jet_jump {A B : K[X]} {r M : ℕ}
    (hb : B.coeff 0 ≠ 0) (h0 : 0 < r) (hr : r ≤ M)
    (h : ∀ m, r ≤ m → m ≤ M → (jet A B m).det = 0) :
    ∃ U V : K[X], IsCoprime U V ∧ max U.natDegree V.natDegree < r ∧
      X^(M+max U.natDegree V.natDegree+1) ∣ A*U+B*V :=
  jump hb hr (fun m hm hm' => singular (h0.trans_le hm) (h m hm hm'))

#print axioms deg_pol
#print axioms pol_coeff
#print axioms times_pol
#print axioms apply_jet
#print axioms singular
#print axioms jet_jump

end ThreeCubesResearch.IX.Pade
