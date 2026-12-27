import Dec27IDPeak
import InertPrimeCancellation

/-! A uniform valuation estimate for a block of cubic values. At primes
two modulo three only one residue class can contribute. -/

namespace ThreeCubesResearch.ID
open Finset

structure Sample (n b a : ℤ) (A : ℕ → ℕ) (N H : ℕ) : Prop where
  bound : ∀ i ∈ range N, A i ≠ 0 ∧ A i ≤ H
  div : ∀ i ∈ range N, (A i:ℤ) ∣ (b+a*i)^3 - n
  clean : ∀ p : ℕ, p.Prime → ∀ i ∈ range N, p ∣ A i → ¬(p:ℤ) ∣ 3*n*a

variable {p N H : ℕ} {a b n : ℤ} {A : ℕ → ℕ}

private theorem sep (hp : p.Prime) (h : Sample n b a A N H)
    {i j : ℕ} (hi : i ∈ range N) (hj : j ∈ range N)
    (hpi : p ∣ A i)
    (same : ((b+a*i:ℤ):ZMod p) = ((b+a*j:ℤ):ZMod p))
    {k : ℕ} (di : p^k ∣ A i) (dj : p^k ∣ A j) :
    (p:ℤ)^k ∣ (i:ℤ)-j := by
  let u : ℤ := b+a*i
  let v : ℤ := b+a*j
  have prod : (p:ℤ)^k ∣ a*(u^2+u*v+v^2)*((i:ℤ)-j) := by
    have x : (p:ℤ)^k ∣ u^3 - n := dvd_trans (by exact_mod_cast di : (p:ℤ)^k ∣ (A i:ℤ))
      (h.div i hi)
    have y : (p:ℤ)^k ∣ v^3 - n := dvd_trans (by exact_mod_cast dj : (p:ℤ)^k ∣ (A j:ℤ))
      (h.div j hj)
    rw [show a*(u^2+u*v+v^2)*((i:ℤ)-j)=(u^3-n)-(v^3-n) by unfold u v;ring]
    exact dvd_sub x y
  have cop : IsCoprime (p:ℤ) (a*(u^2+u*v+v^2)) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    intro hd
    apply h.clean p hp i hi hpi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : ((a*(u^2+u*v+v^2):ℤ):ZMod p)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
    have hr : ((u^3-n:ℤ):ZMod p)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (dvd_trans (by exact_mod_cast hpi : (p:ℤ)∣(A i:ℤ)) (h.div i hi))
    change (u:ZMod p)=(v:ZMod p) at same
    push_cast at hz hr ⊢
    rw [←same] at hz
    linear_combination (u:ZMod p)*hz-3*(a:ZMod p)*hr
  exact cop.pow_left.dvd_of_dvd_mul_left prod

def mult (p : ℕ) := if p%3=2 then 1 else 3

private theorem count (hp : p.Prime) (B : Finset (ZMod p))
    (roots : ∀ x ∈ B, x^3=(n:ZMod p)) : B.card ≤ mult p := by
  let : Fact p.Prime := ⟨hp⟩
  unfold mult
  split
  case isTrue h =>
    exact card_le_one.mpr fun x hx y hy =>
      (InertPrimeCancellation.cube_bijective h).injective ((roots x hx).trans (roots y hy).symm)
  let f := Polynomial.X^3-Polynomial.C (n:ZMod p)
  have hf : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) _
  have inc : B ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    simp [f, Polynomial.IsRoot, roots x hx]
  exact (card_le_card inc).trans (f.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' f).trans_eq Polynomial.natDegree_X_pow_sub_C))

theorem Sample.cost (h : Sample n b a A N H) (hp : p.Prime) :
    (∑ i ∈ range N, (A i).factorization p) ≤
      mult p * (N.factorial.factorization p + Nat.log p H) := by
  let B := (range N).filter fun i => p ∣ A i
  let f (i : ℕ) := ((b+a*i:ℤ):ZMod p)
  have roots : ∀ x ∈ B.image f, x^3=(n:ZMod p) := by
    rintro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,di⟩ := mem_filter.mp hi
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans (by exact_mod_cast di : (p:ℤ)∣(A i:ℤ)) (h.div i hi))
    rw [Int.cast_sub,Int.cast_pow,sub_eq_zero] at hz
    exact hz
  let d := N.factorial.factorization p + Nat.log p H
  have cover : ∀ i ∈ B, f i ∈ B.image f := fun _ hi => mem_image_of_mem _ hi
  calc
    _ = ∑ i ∈ B, (A i).factorization p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hnot
      exact Nat.factorization_eq_zero_of_not_dvd fun hd => hnot (mem_filter.mpr ⟨hi,hd⟩)
    _ = ∑ r ∈ B.image f, ∑ i ∈ B with f i = r, (A i).factorization p :=
      (sum_fiberwise_of_maps_to cover _).symm
    _ ≤ (B.image f).card • d := by
      apply sum_le_card_nsmul
      intro r _
      have sub : (B.filter fun i => f i=r) ⊆ range N :=
        Subset.trans (filter_subset _ _) (filter_subset _ _)
      apply peak hp sub (fun i hi => h.bound i (sub hi))
      intro i hi j hj k di dj
      exact sep hp h (sub hi) (sub hj) (mem_filter.mp (mem_filter.mp hi).1).2
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) di dj
    _ ≤ _ := by rw [smul_eq_mul];exact Nat.mul_le_mul_right _ (count hp _ roots)

#print axioms Sample.cost
end ThreeCubesResearch.ID
