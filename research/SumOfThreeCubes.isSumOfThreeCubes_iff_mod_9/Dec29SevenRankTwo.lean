import Dec29SevenSlices

/-! Slicing along a shortest difference, and along a smallest nonzero cross product with it. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {x y u v c : Vec} {R : ℤ} {S : Finset Vec} {i : Fin 3}

theorem parallel_sz (big : |u i| =sz u) (h : u≠0) (d : cross u v=0) : |v i| =sz v := by
  obtain ⟨j,g⟩ := max_coord v
  have e := congrArg abs (cross_coord d i j)
  rw [abs_mul,abs_mul,big,g] at e
  refine le_antisymm (coord _ _) (le_of_mul_le_mul_left ?_ (sz_pos h))
  rw [e]
  exact mul_le_mul_of_nonneg_right (coord _ _) (abs_nonneg _)

theorem rank_one (b : ∀ x∈S, sz x≤ R) (h : u≠0) (w : sz u≤2*R)
    (m : ∀ x∈S, ∀ y∈S, x≠y → sz u≤ sz (x-y))
    (l : ∀ x∈S, ∀ y∈S, cross u (x-y)=0) :
    (S.card:ℤ)*sz u ≤ 4*R := by
  obtain ⟨i,big⟩ := max_coord u
  have eq (x) (hx : x∈S) (y) (hy : y∈S) : |x i-y i| =sz (x-y) := parallel_sz big h (l x hx y hy)
  have c : (S.card:ℤ)*1*sz u ≤ 4*R*1 := by
    apply slices S (fun x => x i) (sz_pos h) w (by decide)
    · exact fun x hx => (coord _ _).trans (b x hx)
    · intro x hx y hy ne
      rw [eq x hx y hy]
      exact m x hx y hy (fun e => ne (congrFun e _))
    · intro U sub a
      have t : U.card≤1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have g := eq x (sub hx) y (sub hy)
        rw [a x hx y hy,sub_self,abs_zero] at g
        by_contra ne
        exact (sz_pos (sub_ne_zero.mpr ne)).ne g
      omega
  simpa using c

theorem normal (c u x : Vec) (k : dot c u=0) (e : dot c x=0) :
    cross c (cross u x)=0 := by
  ext i
  unfold dot at k e
  fin_cases i <;> simp [cross]
  · linear_combination u 0*e-x 0*k
  · linear_combination u 1*e-x 1*k
  · linear_combination u 2*e-x 2*k

theorem cross_sub (u x y : Vec) : cross u (x-y)=cross u x-cross u y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem rank_two (b : ∀ x∈S, sz x≤ R) (h : u≠0) (w : sz u≤2*R)
    (m : ∀ x∈S, ∀ y∈S, x≠y → sz u≤ sz (x-y))
    (p : c≠0) (g : sz c≤4*sz u*R)
    (a : ∀ x∈S, ∀ y∈S, cross u (x-y)≠0 → sz c≤ sz (cross u (x-y)))
    (k : dot c u=0) (l : ∀ x∈S, ∀ y∈S, dot c (x-y)=0) :
    (S.card:ℤ)*sz c ≤ 32*R^2 := by
  have pu := sz_pos h
  have pr : 0≤ R := by omega
  obtain ⟨i,big⟩ := max_coord c
  have f : (S.card:ℤ)*sz u*sz c ≤ 4*(2*sz u*R)*(4*R) := by
    apply slices S (fun x => cross u x i) (sz_pos p) (by linarith) (by positivity)
    · intro x hx
      exact (coord _ _).trans ((cross_sz _ _).trans (mul_le_mul_of_nonneg_left (b x hx) (by positivity)))
    · intro x hx y hy ne
      have e : |cross u x i-cross u y i| =sz (cross u (x-y)) := by
        have e := parallel_sz big p (normal _ _ _ k (l x hx y hy))
        rw [cross_sub] at e ⊢
        exact e
      rw [e]
      exact a x hx y hy fun d => ne (congrFun (sub_eq_zero.mp ((cross_sub _ _ _).symm.trans d)) _)
    · intro U sub t
      apply rank_one (fun x hx => b x (sub hx)) h w (fun x hx y hy => m x (sub hx) y (sub hy))
      intro x hx y hy
      have e := parallel_sz big p (normal _ _ _ k (l x (sub hx) y (sub hy)))
      by_contra ne
      have z := sz_pos ne
      have e' : cross u (x-y) i=0 := by rw [cross_sub,Pi.sub_apply,t x hx y hy,sub_self]
      rw [e',abs_zero] at e
      exact z.ne e
  apply le_of_mul_le_mul_right _ pu
  linarith

#print axioms rank_one
#print axioms rank_two

end ThreeCubesResearch.Seven
