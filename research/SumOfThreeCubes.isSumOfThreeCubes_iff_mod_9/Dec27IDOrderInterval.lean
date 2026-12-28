import Dec27IDOrderReal

namespace ThreeCubesResearch.ID.Order

theorem second_bounds {H r s N : ℝ} (hH : 0 < H) (hn : 0<N)
    (he : r*s=N) (hl : 9*N<H^2) (hu : 9*N*r<H^2) (hr : H≤3*r) :
    0<s ∧ 9*N^2<s*H^2 ∧ 3*s<H := by
  have hr' : 0 < r := by linarith
  have hs : 0<s := pos_of_mul_pos_right (he.symm ▸ hn) hr'.le
  refine ⟨hs,?_,?_⟩
  · have hv := mul_lt_mul_of_pos_left hu hs
    linear_combination hv-9*N*he
  · apply lt_of_mul_lt_mul_right _ hH.le
    nlinarith [mul_le_mul_of_nonneg_right hr hs.le]

theorem balanced {A B a b c p N : ℤ} {t H r : ℝ}
    (ht : t^3+A*t+B=0) (ha : 0≤(A:ℝ)) (hH : H=A+3*t^2) (hh : 0<H)
    (hp : Prime p) (hd : p ∣ N) (hnd : ¬p^2 ∣ N)
    (hn : 0<(N:ℝ)) (he : norm A B a b c=N)
    (hr : r=evalAt t a b c) (hr' : 0<r) (hs : 9*(N:ℝ)<H^2)
    (hl : 9*(N:ℝ)<r*H^2) (hu : 9*(N:ℝ)*r<H^2) :
    c=0 := by
  have her : norm (A:ℝ) B a b c=(N:ℝ) := by
    unfold norm at *
    exact_mod_cast he
  by_cases hc : 3*r<H
  · refine norm_interval A B t a b c ht ha (hH ▸ hh) (hr ▸ hr') ?_ ?_
    · rw [her,←hr,←hH]
      exact hl
    rw [←hr,←hH]
    exact hc
  let d := u A B a b c
  let e := v B a b c
  let f := w A a b c
  let s := evalAt t d e f
  have hep : r*s=N := by
    dsimp only [s,d,e,f,u,v,w]
    push_cast
    rw [hr,←her]
    simpa only [u,v,w] using real_product A B t a b c ht
  have hef : norm (A:ℝ) B d e f=(N:ℝ)^2 := by
    have htt : norm A B d e f=N^2 := by rw [←he];exact adj_norm A B a b c
    unfold norm at htt ⊢
    exact_mod_cast htt
  obtain ⟨hsp,hsl,hsu⟩ := second_bounds hh hn hep hs hu (le_of_not_gt hc)
  have hf : f=0 := by
    apply norm_interval A B t d e f ht ha (hH ▸ hh) hsp
    · rw [hef,←hH]
      exact hsl
    rw [←hH]
    exact hsu
  exact False.elim (prime_coeff A B a b c p hp (by rwa [he]) (by rwa [he]) hf)

#print axioms second_bounds
#print axioms balanced

end ThreeCubesResearch.ID.Order
