import Dec26PellTail

/-! The shape forced by a nonconstant rational square identity in
the sextic coordinate. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

noncomputable def mainPart (L N : K) : K[X] := X^3+C L*X-C N
noncomputable def bottom (B G : K) : K[X] := C B*X^2+C G
noncomputable def sextic (L N B G : K) : K[X] := mainPart L N ^2 + bottom B G

variable {L N B G : K}

theorem cubic_main (L N : K) : (mainPart L N).Monic ∧ (mainPart L N).natDegree = 3 := by
  have h : (C L * X - C N).natDegree < (X^3 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le (by simp)
    · simp
  unfold mainPart
  rw [add_sub_assoc]
  exact ⟨(monic_X_pow _).add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow _)⟩

theorem bottom_deg (B G : K) : (bottom B G).natDegree ≤ 2 := by
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (by simp)) (by simp))

theorem bottom_nonzero (h : B ≠ 0 ∨ G ≠ 0) : bottom B G ≠ 0 := by
  intro e
  rcases h with h|h
  · apply h
    simpa [bottom] using congrArg (fun p => coeff p 2) e
  · apply h
    simpa [bottom] using congrArg (fun p => eval 0 p) e

theorem sextic_degree (L N B G : K) :
    (sextic L N B G).Monic ∧ (sextic L N B G).natDegree=6 := by
  obtain ⟨hm,hd⟩ := cubic_main L N
  have he : (mainPart L N ^ 2).natDegree = 6 := by rw [natDegree_pow,hd]
  have h : (bottom B G).natDegree < (mainPart L N ^ 2).natDegree :=
    by rw [he];exact lt_of_le_of_lt (bottom_deg B G) (by decide)
  exact ⟨(hm.pow 2).add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans he⟩

theorem eval_quad (hm : p.Monic) (hd : p.natDegree=2) (t : K) :
    p.eval t = t^2+p.coeff 1*t+p.coeff 0 := by
  have h := hm.as_sum
  rw [hd,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at h
  conv_lhs => rw [h]
  simp
  ring

variable [CharZero K]

theorem not_square (hB : B ≠ 0 ∨ G ≠ 0) (hp : p.Monic) (hd : p.natDegree=3)
    (eq : sextic L N B G = p^2) : False := by
  obtain ⟨hm,hg⟩ := cubic_main L N
  have he : bottom B G = (p+mainPart L N)*(p-mainPart L N) := by
    unfold sextic at eq
    linear_combination eq
  have hn := bottom_nonzero hB
  have h3 : 3 ≤ (p+mainPart L N).natDegree := by
    apply le_natDegree_of_ne_zero
    have ha := hp.coeff_natDegree
    have hb := hm.coeff_natDegree
    rw [hd] at ha
    rw [hg] at hb
    rw [coeff_add,ha,hb]
    norm_num
  have h2 := natDegree_le_of_dvd (show p+mainPart L N ∣ bottom B G from ⟨_,he⟩) hn
  exact (show ¬(3:ℕ)≤2 by decide) (h3.trans (h2.trans (bottom_deg B G)))

theorem sextic_obstruction {w : K[X]} {c : K} (hB : B ≠ 0 ∨ G ≠ 0) (hN : N ≠ 0)
    (hd : 0 < max u.natDegree v.natDegree) (hc : IsCoprime u v)
    (he : binary u v 6 (sextic L N B G) = C c*w^2) :
    ∃ a d : K, B ≠ 0 ∧ N= -2*a^3 ∧ 4*B=3*(a^2-d)^2 ∧ 2*L=3*(d-3*a^2) ∧
      G+N^2=(d-3*a^2)^2*d := by
  obtain ⟨hm,hf⟩ := sextic_degree L N B G
  obtain ⟨f,g,hf',hg',e,hg⟩ := cover_split hm hd hc (by rw [hf];exact he)
  rw [e,natDegree_mul (hf'.pow _).ne_zero hg'.ne_zero,natDegree_pow] at hf
  by_cases h : g.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hg' h,mul_one] at e
    exact (not_square hB hf' (by omega) e).elim
  refine ⟨f.coeff 1,g.coeff 0,
    quadratic_tail (b:=f.coeff 0) (c:=g.coeff 1) (G:=G) hB hN ?_⟩
  intro t
  have ht := congrArg (fun p => eval t p) e.symm
  simp only [eval_mul,eval_pow,eval_quad hf' (by omega),eval_quad hg' (by omega)] at ht
  simpa [sextic,mainPart,bottom,add_assoc] using ht

omit [CharZero K] in
theorem binary_formula :
    binary u v 6 (sextic L N B G) =
      (u^3+C L*u*v^2-C N*v^3)^2+C B*u^2*v^4+C G*v^6 := by
  have hm : binary u v 3 (mainPart L N)=u^3+C L*u*v^2-C N*v^3 := by
    have hX : binary u v 3 (X^3)=u^3 := by
      simp [binary,homogenize_X_pow]
    have hL : binary u v 3 (C L*X)=C L*u*v^2 := by
      rw [show 3=2+1 by decide,binary_mul (by simp) (by simp),binary_C,binary_X]
      ring
    have hsub : binary u v 3 (X^3+C L*X-C N) =
        binary u v 3 (X^3+C L*X)-binary u v 3 (C N) := by
      rw [binary,homogenize_sub,_root_.map_sub]
      rfl
    unfold mainPart
    rw [hsub,binary_add,hX,hL,binary_C]
  have hb : binary u v 6 (bottom B G)=C B*u^2*v^4+C G*v^6 := by
    have hX : binary u v 2 (X^2)=u^2 := by simp [binary,homogenize_X_pow]
    unfold bottom
    rw [binary_add,binary_C,show 6=4+2 by decide,binary_mul (by simp) (by simp),binary_C,hX]
    ring
  have h := (cubic_main L N).2.le
  unfold sextic
  rw [binary_add,hb,pow_two,show 6=3+3 by decide,binary_mul h h,hm]
  ring

end ThreeCubesResearch.PellReturn
