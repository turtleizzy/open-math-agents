import CubicRoughGrid
import SquarefreeBonferroniExpansion

/-! Quantitative discrepancy for any multilinear weight with coefficients of magnitude
at most one supported on squarefree moduli up to Q. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset SquarefreeBonferroni

private theorem tau_bound (t : Finset ℕ) (positive : ∀p∈t,0<p) {e V : ℕ}
    (he : 0<e) (h : (∏p∈t,p)≤V^e) : 3^t.card≤3^(3^e)*V := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt he)).mp
  rw [mul_pow,←pow_mul 3 (3^e) e,Nat.mul_comm (3^e) e,pow_mul]
  exact (subpower e t positive).trans (Nat.mul_le_mul_left _ h)

theorem grid_discrepancy (a b c d : ℤ) (cop : IsCoprime a d) (model : RoughGrid a b c d) (X : ℕ) (P : Finset ℕ)
    (prime : ∀p∈P,p.Prime) (w : Finset ℕ→ℝ) (unit : ∀t∈P.powerset, |w t|≤1)
    (Q V e : ℕ) (he : 0<e) (level : ∀t∈P.powerset, w t≠0 → (∏p∈t,p)≤Q)
    (geom : Q≤V^e) :
    |(∑z∈(Ico X (2*X) ×ˢ Ico X (2*X)),evaluate P w (fun p => if model.hit z p then 1 else 0))-
      (X:ℝ)^2*evaluate P w model.weight| ≤ Q*(3^(3^e)*V:ℕ)*(2*(X:ℝ)+Q) := by
  let G := (Ico X (2*X)) ×ˢ (Ico X (2*X))
  let T := P.powerset.filter (fun t => w t≠0)
  let q (t : Finset ℕ) := ∏p∈t,p
  let err (t : Finset ℕ) : ℝ := rho a b c d (q t)*(2*((X:ℝ)/q t)+1)
  have gc : (G.card:ℝ)=X^2 := by simp [G,card_product,Nat.card_Ico,two_mul,pow_two]
  have pr t (ht:t∈P.powerset) : ∀p∈t,p.Prime := fun p hp => prime p (mem_powerset.mp ht hp)
  have mom (t) (ht:t∈P.powerset) := model.moment X t (pr t ht)
  have d0 := grid_transfer P G w (fun z p => if model.hit z p then 1 else 0) model.weight err
    (fun t ht => by rw [gc];exact mom t ht)
  have tc : T.card≤Q := by
    apply le_trans (b:=(Ioc 0 Q).card)
    · apply card_le_card_of_injOn q
      · intro t ht;obtain ⟨h,m⟩ := mem_filter.mp ht
        exact mem_Ioc.mpr ⟨prod_pos (fun p hp => (pr t h p hp).pos),level t h m⟩
      · intro t ht s hs eq;exact modulus_injective (pr t (mem_filter.mp ht).1) (pr s (mem_filter.mp hs).1) eq
    · simp
  have per (t : Finset ℕ) (ht:t∈T) : |w t| * err t ≤ (3^(3^e)*V:ℕ)*(2*(X:ℝ)+Q) := by
    obtain ⟨hh,ne⟩ := mem_filter.mp ht
    have hq := level t hh ne
    have tau := tau_bound t (fun p hp => (pr t hh p hp).pos) he (hq.trans geom)
    have r := (rho_growth a b c d t (pr t hh) cop).trans (Nat.mul_le_mul_right (q t) tau)
    have qr : (0:ℝ)<q t := by exact_mod_cast prod_pos (fun p hp => (pr t hh p hp).pos)
    have R : (rho a b c d (q t):ℝ)≤(3^(3^e)*V:ℕ)*(q t:ℝ) := by exact_mod_cast r
    have nq : (q t:ℝ)≤Q := by exact_mod_cast hq
    have non : 0≤2*((X:ℝ)/q t)+1 := by positivity
    calc _ ≤ err t := by simpa using mul_le_mul_of_nonneg_right (unit t hh) (show 0≤err t by dsimp [err];positivity)
         _ ≤ ((3^(3^e)*V:ℕ)*(q t:ℝ))*(2*((X:ℝ)/q t)+1) := mul_le_mul_of_nonneg_right R non
         _ = (3^(3^e)*V:ℕ)*(2*(X:ℝ)+q t) := by field_simp
         _ ≤ _ := by gcongr
  have supportSum : (∑t∈P.powerset, |w t| * err t)=∑t∈T, |w t| * err t := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro t ht h;have z : w t=0 := by simpa [T,ht] using h
    simp [z]
  rw [gc,supportSum] at d0
  refine d0.trans ((sum_le_sum per).trans ?_)
  simp only [sum_const,nsmul_eq_mul]
  change (T.card:ℝ)*_≤_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tc) (by positivity)

theorem weighted_discrepancy (a b c d : ℤ) (cop : IsCoprime a d) (X : ℕ) (P : Finset ℕ)
    (prime : ∀p∈P,p.Prime) (w : Finset ℕ→ℝ) (unit : ∀t∈P.powerset, |w t|≤1)
    (Q V e : ℕ) (he : 0<e) (level : ∀t∈P.powerset, w t≠0 → (∏p∈t,p)≤Q)
    (geom : Q≤V^e) :
    |(∑z∈(Ico X (2*X) ×ˢ Ico X (2*X)),evaluate P w (fun p => if actualHit a b c d z p then 1 else 0))-
      (X:ℝ)^2*evaluate P w (density a b c d)| ≤ Q*(3^(3^e)*V:ℕ)*(2*(X:ℝ)+Q) :=
  grid_discrepancy a b c d cop (homogeneousGrid a b c d cop) X P prime w unit Q V e he level geom

#print axioms weighted_discrepancy
end ThreeCubesResearch.SquarefreeCubicDensities
