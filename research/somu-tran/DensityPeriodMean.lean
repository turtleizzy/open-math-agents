import DensityLocalMean

namespace SomuTran.Density
open Filter

/-- Divergence of the reciprocal primes supplies any prescribed finite mass
after deleting all primes below a fixed cutoff. -/
theorem large_prime_mass (C : ℕ) (L : ℝ) : ∃ P : Finset ℕ,
    (∀ p∈P, p.Prime ∧ C ≤ p) ∧ L ≤ ∑ p∈P,1/(p:ℝ) := by
  classical
  let f (n : ℕ) := if n.Prime then 1/(n:ℝ) else 0
  have hn : ¬Summable f := by
    have he : f=Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) := by
      funext n
      by_cases hp : n.Prime <;> simp [f,hp]
    rw [he]; exact not_summable_one_div_on_primes
  have hpos (n : ℕ) : 0 ≤ f n := by unfold f; split <;> positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mp hn
  obtain ⟨y,hy,hlarge⟩ := ((eventually_ge_atTop C).and
    (ht.eventually_ge_atTop (L + ∑ p∈Finset.range C,f p))).exists
  let P := (Finset.Ico C y).filter Nat.Prime
  refine ⟨P,fun p hp => ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩,?_⟩
  have hpart := Finset.sum_range_add_sum_Ico f hy
  have he : (∑ p∈P,1/(p:ℝ))=∑ p∈Finset.Ico C y,f p := by rw [Finset.sum_filter]
  rw [he]
  linarith

/-- Product of local weights on a Chinese-remainder period. -/
noncomputable def periodWeight (s : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, localWeight s p (n:ZMod p)

/-- Exact finite factorization of the average, followed by the bound for each
prime. No independence across different integers is assumed. -/
theorem period_mean {s : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2) :
    ∑ n∈Finset.range (∏ p∈P,p), periodWeight s P n ≤
      (∏ p∈P,p:ℕ)*Real.exp (-(∑ p∈P,1/(p:ℝ))/6) := by
  classical
  let a (p : P) : ℕ := p.val
  let W := ∏ p : P,a p
  have hw : W=∏ p∈P,p := Finset.prod_attach P id
  have hwpos : 0 < W := Finset.prod_pos fun p _ => (hP p.val p.property).1.pos
  let : NeZero W := ⟨hwpos.ne'⟩
  let (p : P) : NeZero (a p) := ⟨(hP p.val p.property).1.ne_zero⟩
  have cop : Pairwise (Function.onFun Nat.Coprime a) := by
    intro p q h
    exact (Nat.coprime_primes (hP p p.property).1 (hP q q.property).1).mpr (fun he => h (Subtype.ext he))
  let E := ZMod.prodEquivPi a cop
  let eW : Fin W ≃ ZMod W :=
    { toFun := fun n => (n.val : ZMod W)
      invFun := fun x => ⟨x.val,x.val_lt⟩
      left_inv := fun n => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt n.isLt])
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have reduce (n : Fin W) (p : P) :
      E (eW n) p = (n.val:ZMod (a p)) := by
    change ZMod.prodEquivPi a cop ((n.val:ℕ):ZMod W) p = _
    rw [ZMod.prodEquivPi_apply]
    exact map_natCast _ _
  have hsum : (∑ n∈Finset.range W, periodWeight s P n) =
      ∏ p:P, ∑ x:ZMod (a p),localWeight s (a p) x := by
    rw [← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
    let e := eW.trans E.toEquiv
    rw [← e.sum_comp (fun x => ∏ p:P,localWeight s (a p) (x p))]
    apply Finset.sum_congr rfl
    intro n _
    unfold periodWeight
    rw [← Finset.prod_attach P (fun p => localWeight s p (n.val:ZMod p))]
    apply Finset.prod_congr rfl
    intro p _
    change _=localWeight s (a p) (E (eW n) p)
    rw [reduce]
  have hbound : (∏ p:P, ∑ x:ZMod (a p), localWeight s (a p) x) ≤
      ∏ p:P,(a p:ℝ)*Real.exp (-(1/(6*(a p:ℝ)))) := by
    apply Finset.prod_le_prod
    · intro p _; exact Finset.sum_nonneg fun x _ => (localWeight_pos _ _ (hP p p.property).1.pos x).le
    · intro p _; exact local_mean (hP p p.property).1 (hP p p.property).2.1 (hP p p.property).2.2
  rw [←hw,hsum]
  apply hbound.trans_eq
  rw [Finset.prod_mul_distrib,←Real.exp_sum]
  congr 1
  · exact_mod_cast (rfl : (∏ p:P,a p)=W)
  · congr 1
    rw [← Finset.sum_attach P (fun p => 1/(p:ℝ)),←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring

end SomuTran.Density
