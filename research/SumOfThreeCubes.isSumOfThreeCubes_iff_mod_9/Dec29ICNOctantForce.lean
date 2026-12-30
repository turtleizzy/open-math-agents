import Dec29ICNOctantContact

/-! Pairwise coprime local witnesses force a common projective contact
with finite, explicit arithmetic tests. -/
namespace ThreeCubesResearch.ICN.Octant.Cub

open Finset

variable {I : Type} [Fintype I] {Q M t : I → ℤ}

theorem product_test (q : ∀ i, 0 < Q i) (m : ∀ i, M i ≠ 0)
    (co : Pairwise (fun i j => IsCoprime (Q i) (Q j)))
    (mb : ∀ i, |M i|^3 ≤ Q i^2) {z : ℤ} (b : |z|^3 < ∏ i, Q i)
    (dvd : ∀ i, Q i ∣ M i*z) : z = 0 := by
  by_contra ne
  have pos : 0 < ∏ i, Q i := prod_pos (fun i _ => q i)
  have p : (∏ i, Q i) ∣ (∏ i, M i)*z := by
    apply Fintype.prod_dvd_of_coprime co
    intro i
    exact dvd_trans (dvd i) (mul_dvd_mul_right (dvd_prod_of_mem M (mem_univ i)) _)
  have x : (∏ i, Q i) ≤ |(∏ i, M i)*z| := by
    apply Int.le_of_dvd _ ((dvd_abs _ _).mpr p)
    exact abs_pos.mpr (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => m i) ne)
  have y := pow_le_pow_left₀ pos.le x 3
  rw [abs_mul,mul_pow,Finset.abs_prod,←Finset.prod_pow (f:=fun i => |M i|)] at y
  have w : (∏ i, |M i|^3) ≤ (∏ i, Q i)^2 := by
    rw [←Finset.prod_pow]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => mb i)
  have bad := mul_lt_mul_of_pos_left b (by positivity : 0 < (∏ i, Q i)^2)
  rw [←pow_succ] at bad
  exact (not_lt_of_ge (y.trans (mul_le_mul_of_nonneg_right w (by positivity)))) bad

def tests (F : Cub) (H : Quad) : Finset ℤ :=
  {F.delta, H.eval F.N (2*F.D), (H.eval (-F.b) (3*F.a))^2, F.c, F.d}

theorem force {F : Cub} {H : Quad}
    (nz : ¬(F.a = 0 ∧ F.b = 0 ∧ F.c = 0 ∧ F.d = 0))
    (hits : ∀ i, F.Hit H (Q i) (M i) (t i))
    (q : ∀ i, 0 < Q i) (m : ∀ i, M i ≠ 0)
    (co : Pairwise (fun i j => IsCoprime (Q i) (Q j)))
    (mb : ∀ i, |M i|^3 ≤ Q i^2)
    (b : ∀ z ∈ F.tests H, |z|^3 < ∏ i, Q i) :
    ∃ r s : ℤ, s ≠ 0 ∧ F.eval r s = 0 ∧ F.deriv r s = 0 ∧ H.eval r s = 0 := by
  have z := product_test q m co mb (b F.delta (by simp [tests]))
    (fun i => delta_dvd (hits i))
  by_cases d : F.D = 0
  · by_cases a : F.a = 0
    · have v : F.b = 0 := by simpa [D,a] using d
      have w := product_test q m co mb (b F.c (by simp [tests]))
        (fun i => by simpa [deriv,a,v] using (hits i).grd)
      have y := product_test q m co mb (b F.d (by simp [tests]))
        (fun i => by simpa [eval,a,v,w] using (hits i).val)
      exact False.elim (nz ⟨a,v,w,y⟩)
    obtain ⟨f,g⟩ := triple_equations z d a
    have r := product_test q m co mb
      (b ((H.eval (-F.b) (3*F.a))^2) (by simp [tests]))
      (fun i => triple_dvd (hits i) d)
    exact ⟨_,_,mul_ne_zero (by decide : (3:ℤ) ≠ 0) a,f,g,by simpa using r⟩
  obtain ⟨f,g⟩ := double_equations z
  have r := product_test q m co mb (b (H.eval F.N (2*F.D)) (by simp [tests]))
    (fun i => quadratic_dvd (hits i))
  exact ⟨_,_,mul_ne_zero (by decide : (2:ℤ) ≠ 0) d,f,g,r⟩

#print axioms product_test
#print axioms force

end ThreeCubesResearch.ICN.Octant.Cub
