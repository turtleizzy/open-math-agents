import Dec28GROuter

/-!
Two successive order constraints at a root of the outer leading
polynomial. They yield divisibility by 27 and then by a further 9.
-/

namespace ThreeCubesResearch.GRArtin
open Polynomial

variable {K : Type*} [Field K] {x : K} {A P Q L F G D B : K[X]}

private theorem mult_pow (h : F≠0) (x : K) (i : ℕ) :
    rootMultiplicity x (F^i) = i * rootMultiplicity x F := by
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h) h),ih,Nat.succ_mul]

private theorem mult_congruent (hF : F≠0) (hd : D∣F-G)
    (h : rootMultiplicity x F<rootMultiplicity x D) :
    G≠0 ∧ rootMultiplicity x G=rootMultiplicity x F := by
  have h₁ : (X-C x)^(rootMultiplicity x F+1)∣F-G :=
    ((pow_dvd_pow _ (Nat.succ_le_of_lt h)).trans (pow_rootMultiplicity_dvd D x)).trans hd
  have h₂ : ¬(X-C x)^(rootMultiplicity x F+1)∣G := by
    intro b
    have t := dvd_add h₁ b
    rw [sub_add_cancel] at t
    have := (le_rootMultiplicity_iff hF).mpr t
    omega
  have h₃ : G≠0 := by intro t;apply h₂;rw [t];exact dvd_zero _
  have h₄ := dvd_sub (pow_rootMultiplicity_dvd F x)
    ((pow_dvd_pow _ (Nat.le_succ (rootMultiplicity x F))).trans h₁)
  rw [sub_sub_cancel] at h₄
  rw [←le_rootMultiplicity_iff h₃] at h₄ h₂
  exact ⟨h₃,by omega⟩

theorem first_order (ha : A≠0) (hx : 0<rootMultiplicity x A) (hp : P.eval x≠0)
    (e : A^2*P=Q^3) (r : A∣P^2*Q-L^9) :
    27∣rootMultiplicity x A ∧ 2*rootMultiplicity x A=27*rootMultiplicity x L := by
  have hp₀ : P≠0 := by intro f;apply hp;rw [f,eval_zero]
  have he := mul_ne_zero (pow_ne_zero 2 ha) hp₀
  have hq : Q≠0 := by intro f;apply he;rw [e,f];ring
  have hm := congrArg (rootMultiplicity x) e
  rw [rootMultiplicity_mul he,mult_pow ha,mult_pow hq,
    rootMultiplicity_eq_zero (show ¬ P.IsRoot x from hp)] at hm
  have ht := mul_ne_zero (pow_ne_zero 2 hp₀) hq
  have h₁ : rootMultiplicity x (P^2*Q)<rootMultiplicity x A := by
    rw [rootMultiplicity_mul ht,mult_pow hp₀,rootMultiplicity_eq_zero
      (show ¬ P.IsRoot x from hp)]
    omega
  obtain ⟨hl,h₂⟩ := mult_congruent ht r h₁
  have hl₀ : L≠0 := by intro t;apply hl;rw [t];ring
  rw [rootMultiplicity_mul ht,mult_pow hp₀,mult_pow hl₀,rootMultiplicity_eq_zero
    (show ¬ P.IsRoot x from hp)] at h₂
  omega

variable [CharP K 3]

theorem second_order (hd : D≠0) (hx : 0<rootMultiplicity x D)
    (hp : B.eval x≠0) (hl : L.eval x≠0)
    (e : C (B.eval x)-B=D^2*L) (r : D^9∣B^7-L^9) :
    9∣rootMultiplicity x D := by
  let c := C (B.eval x)
  let J := c^6+c^5*B+c^4*B^2+c^3*B^3+c^2*B^4+c*B^5+B^6
  have h₁ : J.eval x≠0 := by
    have h₃ : (3:K)=0 := by simpa using (CharP.cast_eq_zero K 3)
    have h₄ : J.eval x=(B.eval x)^6 := by
      unfold J c
      simp only [eval_add,eval_mul,eval_pow,eval_C]
      linear_combination 2*(B.eval x)^6*h₃
    rw [h₄]
    exact pow_ne_zero _ hp
  have hj : J≠0 := by intro f;apply h₁;rw [f,eval_zero]
  have hl₀ : L≠0 := by intro f;apply hl;rw [f,eval_zero]
  have h₂ : D^2*L*J=c^7-B^7 := by rw [←e];unfold J c;ring
  have h₃ : (L.eval x)^9=(B.eval x)^7 := by
    obtain ⟨W,hW⟩ := r
    have h := congrArg (eval x) hW
    have h₀ : D.eval x=0 := (rootMultiplicity_pos hd).mp hx
    rw [eval_sub,eval_pow,eval_pow,eval_mul,eval_pow,h₀,zero_pow (by decide : 9≠0),zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  have h₄ : D^9∣D^2*L*J-(C (L.eval x)-L)^9 := by
    rw [h₂,show (C (L.eval x)-L)^9=((C (L.eval x)-L)^3)^3 by ring,
      sub_pow_char,sub_pow_char]
    rw [show ((C (L.eval x))^3)^3=c^7 by
      rw [show ((C (L.eval x))^3)^3=C ((L.eval x)^9) by rw [map_pow];ring,h₃,map_pow]]
    rw [show (L^3)^3=L^9 by ring,show c^7-B^7-(c^7-L^9)= -(B^7-L^9) by ring]
    exact dvd_neg.mpr r
  have u := mul_ne_zero (pow_ne_zero 2 hd) hl₀
  have v := mul_ne_zero u hj
  have h₅ : rootMultiplicity x (D^2*L*J)=2*rootMultiplicity x D := by
    rw [rootMultiplicity_mul v,rootMultiplicity_mul u,mult_pow hd,rootMultiplicity_eq_zero
      (show ¬ L.IsRoot x from hl),rootMultiplicity_eq_zero (show ¬ J.IsRoot x from h₁)]
    omega
  obtain ⟨h₆,h₇⟩ := mult_congruent v h₄
    (show rootMultiplicity x (D^2*L*J)<rootMultiplicity x (D^9) by rw [h₅,mult_pow hd];omega)
  have h₈ : C (L.eval x)-L≠0 := by intro t;apply h₆;rw [t];ring
  rw [h₅,mult_pow h₈] at h₇
  omega

#print axioms first_order
#print axioms second_order

end ThreeCubesResearch.GRArtin
