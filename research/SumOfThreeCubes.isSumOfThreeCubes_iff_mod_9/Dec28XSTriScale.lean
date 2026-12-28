import Dec28XSTriSquareRate

/-! Bounded seeds and one rescaling step give a uniform starting depth
for the classes represented by at most two nonzero cubic residues. -/
namespace ThreeCubesResearch.XS.Tri

theorem triple_digits (x : Ternary) (j : ℕ) :
    (digits (3*x.lim)).val (j+1)=3*x.val j := by
  apply Ternary.val_eq
  · rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3),pow_succ]
    linarith [x.centered j]
  · rw [digits_limit,pow_succ']
    push_cast
    rw [←mul_sub]
    exact mul_dvd_mul_left _ (x.error j)

theorem Strong.scale {n : ℤ} {J r : ℕ} (h : Strong n J r) :
    Strong (27*n) (J+1) (r+2) := by
  obtain ⟨x,y,z,t⟩ := h
  refine ⟨digits (3*x.lim),digits (3*y.lim),digits (3*z.lim),?_⟩
  rintro (_|j) hj
  · omega
  obtain ⟨u,g⟩ := t j (by omega)
  refine ⟨u,?_⟩
  rw [triple_digits,triple_digits,triple_digits,show j+1+(r+2)=3+(j+r) by omega,pow_add _ 3]
  linear_combination 27*g

theorem bounded_seed {n b : ℤ} (unit : ¬3∣b) (root : 9∣b^3+1-n)
    (short : ¬243∣n) :
    ∃ t : ℤ, ∃ e : ℕ, Seed 1 n t e ∧ e≤4 ∧ 2*allowance 1 t<3^13 := by
  obtain ⟨e,m,h,u⟩ := order_three (n:=n) (by intro p; apply short; simp [p])
  have he : e≤4 := by
    by_contra! f
    apply short
    rw [h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (3:ℤ) (by omega : 5≤e)) _
  obtain ⟨t,ht,q,g⟩ := ramified (a:=1) (n:=n-1) b
    (by simp; omega) (by simpa using unit_pow unit 2) (e+2)
  rw [one_mul,pow_add] at g
  have z : ¬3∣t := by
    intro p
    have := p.trans (dvd_pow_self t (by decide : (3:ℕ)≠0))
    have a := dvd_mul_of_dvd_left (dvd_pow_self (3:ℤ) (by omega : e+2≠0)) q
    rw [pow_add] at a
    have v := unit_pow unit 3
    omega
  refine ⟨t,e,⟨by decide,z,m+9*q,by linear_combination g+h,by omega,?_⟩,he,?_⟩
  · refine ⟨-q,?_⟩
    rw [pow_add]
    linear_combination h
  · have d := ht.trans_le (pow_le_pow_right₀ (by decide) (by omega : e+2≤6))
    have e : |t|≤729 := by norm_num at d; omega
    unfold allowance
    rw [one_mul,abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) e 2]

theorem bounded_start {n b : ℤ} (unit : ¬3∣b) (root : 9∣b^3+1-n)
    (short : ¬243∣n) (r : ℕ) : Strong n (r+29) (r+1) := by
  obtain ⟨t,e,s,le,hC⟩ := bounded_seed unit root short
  let k := r/2+7
  let N := n-(3:ℤ)^(3*k)
  have thick : (3:ℤ)^(e+2)∣N-n := by
    unfold N
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact pow_dvd_pow _ (by dsimp [k]; omega)
  obtain ⟨x,y,p⟩ := s.solve (D:=k+1) (by dsimp [k]; omega) thick
  have bound {a : ℤ} (h : |a|≤allowance 1 t*3^(2*(k+1))) : 2*|a|<3^(r+29) := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by decide)
      (by dsimp [k]; omega : 13+2*(k+1)≤r+29))
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤2)).trans_lt (by
      rw [←mul_assoc]
      exact mul_lt_mul_of_pos_right hC (by positivity))
  obtain ⟨v,hv⟩ := (pow_dvd_pow (3:ℤ) (by omega : 3*k+2≤3*(k+1)+1)).trans p.accurate
  rw [one_mul,pow_add] at hv
  unfold N at hv
  refine Strong.weaken (scaled_tail (bound p.sx) (bound p.sy)
    (by dsimp [k]; omega : k<r+29) (n:=n) (v:=1-9*v) (by omega) ?_)
    le_rfl (by dsimp [k]; omega)
  linear_combination -hv

#print axioms Strong.scale
#print axioms bounded_seed
#print axioms bounded_start
end ThreeCubesResearch.XS.Tri
