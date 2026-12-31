import Dec31ACSquares

/-! A bounded reader in the case of parallel normals, including zero entries. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

theorem low_ratio (h : Large R n P) (hn : ¬ Represented n)
    (d : a ≠ 0) (ac : Cost R 2 a) (uc : ∀ i, Cost R 2 (A i))
    (g : ∀ m X, Fit n P m X → Sample m n a A X) (i : Fin 3) :
    ∃ u v, Read R n P i u v := by
  by_cases z : A i = 0
  · refine ⟨0,a,d,zero_cost h.two _,ac.raise h.two (by decide),fun m X f => ?_⟩
    have e := dvd_mul_of_dvd_right ((g m X f).squares i) (-a)
    convert e using 1 <;> try rfl
    rw [z]
    ring
  have lift {t : ℤ} (v : Cost R 2 t) : Cost (R^2) 1 t := single v
  have b : 16 ≤ R^2 := h.big.trans (le_self_pow₀ (by have := h.big;omega) (by decide))
  have lim := sizes b (lift (h.level.raise h.two (by decide))) (lift ac)
    (lift (uc i)) (lift (uc (i+1))) (lift (uc (i+2)))
  have drop {k : ℕ} {t : ℤ} (w : Cost (R^2) k t) : Cost R (2*k) t := by
    unfold Cost at *
    rw [pow_mul]
    exact w
  have t : splitFactor n a (A i) (A (i+1)) (A (i+2)) ≠ 0 := by
    intro e
    apply mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) (forbidden hn d (A (i+1))))
      (forbidden hn d (A (i+2)))
    apply h.force (drop lim.1) (by decide)
    intro m X f
    simpa only [e,mul_zero,zero_mul,sub_zero] using ((g m X f).formulas i).2
  refine ⟨_,_,read_linear h.toSmall ?_ (drop lim.2.2) (drop lim.2.1)
    (by decide) (by decide) (fun m X f => ((g m X f).formulas i).1)⟩
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by decide) (nz_of_absent hn)) (pow_ne_zero 2 d)) z) t

theorem Large.one (h : Large R n P) (hn : ¬ Represented n) (r : P A a)
    (z : A ≠ 0) (e : ∀ B b, P B b → cross A B = 0) (i : Fin 3) :
    ∃ u v, Read R n P i u v := by
  apply low_ratio (A:=n • A) h hn (h.den hn r z e)
    ((h.charge A a r).raise h.two (by decide)) _ (fun _ _ f => f.squares r e) i
  exact fun j => h.level.mul (h.normal A a r j)

#print axioms Large.one

end
end ThreeCubesResearch.AC
