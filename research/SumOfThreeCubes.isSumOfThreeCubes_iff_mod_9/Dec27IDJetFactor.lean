import Dec27IDJetHermite

/-! Every nonconstant coordinate t V(t³/n) with cube divisor D admits
    an improvement. The new divisor degree is measured in the variable u=t³/n. -/

open Polynomial

namespace ThreeCubesResearch.IDJetGrow

theorem factor {V D : ℚ[X]} (hv : V ≠ 0) (hd : D^3 ∣ 1-X*V^3) :
    ∃ H : ℚ[X], H.eval 0 ≠ 0 ∧ H.natDegree ≠ 0 ∧
      IsCoprime H (derivative H) ∧ D^3*H ∣ 1-X*V^3 := by
  obtain ⟨R,hr⟩ := hd
  have he := congrArg (eval 0) hr
  simp only [eval_sub,eval_one,eval_mul,eval_X,zero_mul,sub_zero,eval_pow] at he
  have hD : D ≠ 0 := by intro h; simp [h] at he
  have hR : R ≠ 0 := by intro h; simp [h] at he
  have hv' : (X*V^3).natDegree = 1+3*V.natDegree := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hv),natDegree_pow,natDegree_X]
  have h := congrArg natDegree hr
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one,hv'];omega),
    hv',natDegree_mul (pow_ne_zero 3 hD) hR,natDegree_pow] at h
  obtain ⟨H,hH,hf⟩ := WfDvdMonoid.exists_irreducible_factor
    (a := R) (fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega) hR
  refine ⟨H, ?_, ?_, hH.separable, by rw [hr]; exact mul_dvd_mul_left _ hf⟩
  · obtain ⟨B,hb⟩ := hf
    intro h₀
    simp [hb,h₀] at he
  · have hpos := degree_pos_of_irreducible hH
    rw [degree_eq_natDegree hH.ne_zero] at hpos
    intro h₀
    simp [h₀] at hpos

theorem transfer {V D H : ℚ[X]} (hv : V ≠ 0) (hd : D^3*H ∣ 1-X*V^3)
    (h₀ : H.eval 0 ≠ 0) (hh : H.natDegree ≠ 0)
    (hs : IsCoprime H (derivative H)) (c : ℚ) (hc : c ≠ 0) :
    ∃ Q V' D' : ℚ[X], Q.eval 0 = c ∧ D'^3 ∣ 1-X*V'^3 ∧
      V'=Q*V.comp (X*Q^3) ∧ D'=D.comp (X*Q^3)*H ∧
      (3*V'.natDegree+1)=(3*V.natDegree+1)*(3*Q.natDegree+1) ∧
      D'.natDegree = D.natDegree*(3*Q.natDegree+1)+H.natDegree ∧
      3*Q.natDegree+1 ≤ 9*H.natDegree+1 := by
  obtain ⟨Q,hq,hc',hb⟩ := hermite h₀ hh hs c
  have hQ : Q ≠ 0 := by intro h; simp [h] at hc'; exact hc hc'.symm
  have hD : D ≠ 0 := by intro h; simp [h] at hd; have := congrArg (eval 0) hd; simp at this
  have hH : H ≠ 0 := by intro h; simp [h] at h₀
  let T : ℚ[X] := X*Q^3
  have ht : T.natDegree = 3*Q.natDegree+1 := by
    dsimp [T]
    rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hQ),natDegree_pow,natDegree_X,add_comm]
  have nz : ∀ B : ℚ[X], B≠0 → B.comp T ≠0 := by
    intro B hB h
    have hdeg := congrArg natDegree h
    rw [natDegree_comp,ht,natDegree_zero] at hdeg
    have h₀ : B.natDegree=0 := (mul_eq_zero.mp hdeg).resolve_right (by omega)
    rw [eq_C_of_natDegree_eq_zero h₀,C_comp] at h
    exact hB ((eq_C_of_natDegree_eq_zero h₀).trans h)
  refine ⟨Q, Q*V.comp T, D.comp T*H, hc', ?_, rfl, rfl, ?_, ?_, by omega⟩
  · obtain ⟨A,hA⟩ := hd
    obtain ⟨B,hB⟩ := hq
    have he := congrArg (fun f : ℚ[X] => f.comp T) hA
    change H.comp T = _ at hB
    simp only [sub_comp,one_comp,mul_comp,pow_comp,X_comp,hB] at he
    refine ⟨B*A.comp T, ?_⟩
    rw [mul_pow,←mul_assoc]
    change 1-T*V.comp T^3 = _
    rw [he]
    ring
  · rw [natDegree_mul hQ (nz V hv),natDegree_comp,ht]; ring
  · rw [natDegree_mul (nz D hD) hH,natDegree_comp,ht]

#print axioms factor
#print axioms transfer
end ThreeCubesResearch.IDJetGrow
