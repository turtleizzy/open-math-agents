import Dec28XSMarkers

/-! A shell bound and arbitrarily distant isolated occurrences of each
color suffice for the joint algebraic independence theorem. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset

variable {ι : Type*} {S : Set ℕ} {d : ℕ}

noncomputable def charge (g : Bounded S) : ℕ → ℕ
  | 0 => 1
  | d+1 => g.bound (d+1)*((d+1)*charge g d)

theorem Bounded.cover_card (g : Bounded S) (d t : ℕ) :
    (cover S d t).card ≤ charge g d := by
  induction d generalizing t with
  | zero => simp [cover,charge]
  | succ d ih =>
    rw [cover,charge]
    refine (card_biUnion_le_card_mul _ _ ((d+1)*charge g d) ?_).trans
      (Nat.mul_le_mul_right _ (g.bin_card _ _))
    intro m _
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (ih _)

theorem Bounded.multiplicity (g : Bounded S) (A : Finset (List ℕ))
    (h : ∀ l ∈ A, Over S l ∧ l.length=d) (t : ℕ) :
    (A.filter (fun l => l.sum=t)).card ≤ charge g d := by
  refine (card_le_card ?_).trans (g.cover_card d t)
  intro l hl
  obtain ⟨a,b⟩ := mem_filter.mp hl
  exact (h l a).1.cover_mem (h l a).2 b

theorem Bounded.digit_bound (g : Bounded S) (A : Finset ι) (c : ι → ℤ)
    (P : ι → Finset (List ℕ)) (d : ι → ℕ)
    (h : ∀ i ∈ A, ∀ l ∈ P i, Over S l ∧ l.length=d i) (t : ℕ) :
    |digit A c P t| ≤ ∑ i ∈ A, |c i| * (charge g (d i):ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i im
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.multiplicity _ (h i im) t)
    (abs_nonneg _)


variable [DecidableEq ι] {A : Finset (ι →₀ ℕ)} {c : ℕ → ι}

theorem Bounded.separate (g : Bounded S) (hc : Marks S c) (hA : A.Nonempty)
    (p : (ι →₀ ℕ) → ℤ) (nz : ∀ a∈A, p a≠0) :
    ∃ J : ℕ, ¬(2:ℤ)^J ∣
      ∑ a ∈ A, p a * ∏ i ∈ a.support, (block (slice S J) c i)^a i := by
  obtain ⟨a,ha,mx⟩ := A.exists_max_image (fun b => (word b).length) hA
  obtain ⟨D,hd⟩ := pow_unbounded_of_one_lt
    (∑ b∈A, |p b| * (charge g (word b).length:ℤ)) (by decide : (1:ℤ)<2)
  obtain ⟨u,uc,iso⟩ := g.isolate hc (word a) D
  let J := u.sum+D+1
  refine ⟨J,?_⟩
  intro d
  simp_rw [term S c J] at d
  change (2:ℤ)^J ∣ expansion A p (terms S c J) at d
  have eq := dvd_sub d (truncate_expansion A p (terms S c J) J)
  rw [sub_sub_cancel] at eq
  apply survive (digit A p (terms S c J)) _ (active iso uc mx ha p (nz _ ha)
    (by dsimp [J]; omega)) (clear iso uc mx p J) eq
  intro t
  refine (g.digit_bound _ _ _ (fun b => (word b).length) ?_ t).trans_lt hd
  intro i _ l hl
  exact ⟨(of_term hl).1,(of_term hl).2.1⟩

theorem Bounded.nonzero (g : Bounded S) (hc : Marks S c) (hA : A.Nonempty)
    (p : (ι →₀ ℕ) → ℤ) (nz : ∀ a∈A, p a≠0) :
    (∑ a ∈ A, (p a:ℤ_[2]) * ∏ i ∈ a.support, (series S c i).lim^a i) ≠ 0 := by
  intro h
  obtain ⟨J,hj⟩ := g.separate hc hA p nz
  have eq := congrArg (PadicInt.toZModPow J) h
  simp only [map_sum,map_mul,map_prod,map_pow,map_intCast,map_zero,
    Digits.read _ (le_refl J)] at eq
  apply hj
  rw [show (2:ℤ)^J=↑((2:ℕ)^J) by simp,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact eq

theorem Bounded.independent (g : Bounded S) (hc : Marks S c) :
    AlgebraicIndependent ℚ (scalar S c) := by
  apply algebraicIndependent_iff.mpr
  intro p h
  by_contra ne
  obtain ⟨D,q,e⟩ := denoms p.support (fun a => MvPolynomial.coeff a p)
    (fun _ h => MvPolynomial.mem_support_iff.mp h)
  apply g.nonzero hc (MvPolynomial.support_nonempty.mpr ne) q (fun a h => (e a h).1)
  have hinj : Function.Injective (algebraMap ℤ_[2] ℚ_[2]) := fun _ _ h => Subtype.ext h
  apply hinj
  rw [map_zero,map_sum]
  have hd := congrArg (fun t : ℚ_[2] => (D:ℚ_[2])*t) h
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq] at hd
  rw [mul_sum,mul_zero] at hd
  refine Eq.trans ?_ hd
  apply sum_congr rfl
  intro a ha
  have eq := congrArg (algebraMap ℚ ℚ_[2]) (e a ha).2
  rw [map_intCast,map_mul,map_natCast] at eq
  rw [map_mul,map_intCast,eq,map_prod,mul_assoc]
  simp only [map_pow,PadicInt.algebraMap_apply,scalar]


#print axioms Bounded.independent
end ThreeCubesResearch.XS.Sparse
