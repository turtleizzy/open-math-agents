import Dec27IDOrderRotation

namespace ThreeCubesResearch.ID.Order

theorem positive {A B a b c : ℤ} {t : ℝ} (ht : t^3+A*t+B=0)
    (ha : 0≤(A:ℝ)) (hn : 0<norm A B a b c) : 0<evalAt t a b c := by
  have h1 : 0<norm (A:ℝ) B a b c := by
    unfold norm at hn ⊢
    exact_mod_cast hn
  rw [← real_product _ _ _ _ _ _ ht] at h1
  apply pos_of_mul_pos_left h1
  have h2 := real_ineq A B t a b c ht ha
  exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) h2) (by norm_num)

theorem orbit {A B a b c d e f : ℤ} {t L H : ℝ}
    (ht : t^3+A*t+B=0) (ha : 0≤(A:ℝ)) (hn : 0<norm A B a b c)
    (he : norm A B d e f=1) (hy : 1<evalAt t d e f)
    (hl : 0<L) (hu : evalAt t d e f * L < H) :
    ∃ x y z : ℤ, norm A B x y z=norm A B a b c ∧
      L<evalAt t x y z ∧ evalAt t x y z<H := by
  obtain ⟨k,hk⟩ := rotation _ _ _ _ (positive ht ha hn) hy hl hu
  rcases hk with hk|hk
  · obtain ⟨x,y,z,h1,h2⟩ := power A B a b c d e f t ht he k
    exact ⟨x,y,z,h1,by rwa [h2]⟩
  obtain ⟨i,j,l,hi,hj⟩ := inverse A B d e f t ht he
  obtain ⟨x,y,z,h1,h2⟩ := power A B a b c i j l t ht hi k
  exact ⟨x,y,z,h1,by rwa [h2,hj]⟩

#print axioms positive
#print axioms orbit
end ThreeCubesResearch.ID.Order
