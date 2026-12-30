import Dec30QCDnsReal

/-! The arithmetic choices are dense over the reals in every prescribed class. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

variable {lo hi : ℝ}

theorem positive_avoid (hu : (c.natAbs:ℤ) < u) (hv : 0 < v) (hd : 0 < d) :
    0 < avoid n u v c d := by
  rw [Int.natCast_natAbs] at hu
  have m : 0 < u := (abs_nonneg _).trans_lt hu
  have w := le_mul_of_one_le_left m.le (show 1 ≤ d by omega)
  have z : 0 < d*u-c := by have := le_abs_self c; omega
  unfold avoid
  positivity

theorem index (hd : 0 < d) (L : ℕ) (v : (L:ℤ) < w) :
    (L:ℤ) < (1+d*w)^3 ∧ 1 < (1+d*w)^3 := by
  have g := le_mul_of_one_le_left (show 0 ≤ w by omega) (show 1 ≤ d by omega)
  have m : 1+d*w ≤ (1+d*w)^3 :=
    by simpa using pow_le_pow_right₀ (show 1 ≤ 1+d*w by omega) (by decide : 1≤3)
  omega

theorem frac_eq (e : 3*i=n*((u+c*w)^3+n^2*v^3)) (d : ℤ) :
    (i:ℝ)/((1+d*w)^3:ℤ)=frac n u v c d w := by
  have a := congrArg (fun z : ℤ => (z:ℝ)) e
  push_cast at a
  unfold frac
  push_cast
  rw [←a,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem dense (nz : n ≠ 0) (hp : Sft.Pattern n) (hm : M ≠ 0)
    (hn : IsCoprime (M:ℤ) (630*n)) (hk : IsCoprime (M:ℤ) k) (e : lo < hi) (L : ℕ) :
    ∃ i j : ℤ, (L:ℤ) < j ∧ 1 < j ∧ (i:ℝ)/j ∈ Set.Ioo lo hi ∧
      i ≡ k [ZMOD (M:ℤ)] ∧ j ≡ 1 [ZMOD (M:ℤ)] ∧ Chosen n i j := by
  obtain ⟨c,d,hd,x⟩ := target nz e
  obtain ⟨u,v,hu,hv,m⟩ := make_mark nz hm hn hk c.natAbs
  have y := positive_avoid (n:=n) hu hv hd
  have g := mul_pos (mul_pos (mesh_pos nz hm) hv) y
  obtain ⟨K,z⟩ := near u v hd x
  obtain ⟨w,t,b,f⟩ := large_step nz hd g (K+L)
  have d₁ : mesh n M ∣ w := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans b
  have d₂ : v ∣ w := (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans b
  have d₃ : avoid n u v c d ∣ w := (dvd_mul_left _ _).trans b
  have h : 1+d*w ≡ 1 [ZMOD mesh n M] :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr (dvd_mul_of_dvd_right d₁ d))
  obtain ⟨i,r,p,q,j⟩ := (m.move d₁ d₂ c).build nz hp hn h f (coprime_step d₃)
  obtain ⟨j₁,j₂⟩ := index (w:=w) hd L (by omega)
  exact ⟨i,_,j₁,j₂,by rw [frac_eq r d]; exact z w (by omega),p,q,j⟩

#print axioms dense

end Dns

end ThreeCubesResearch.QC
