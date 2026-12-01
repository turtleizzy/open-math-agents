import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! An elementary bound for all squarefree moduli divisible by a fixed conductor.
The bound uses the same coprimality and Möbius weights as the Goldbach R2.H2.R1.H2
progression sum. -/

namespace GoldbachConductor

open Finset

noncomputable def mass (k : ℕ) : ℝ := 1 / (k.totient : ℝ)

def squarefreeUpTo (Y : ℕ) : Finset ℕ := (Icc 1 Y).filter Squarefree

noncomputable def selberg (Y : ℕ) : ℝ := ∑ k ∈ squarefreeUpTo Y, mass k

lemma mass_mul {a b : ℕ} (h : a.Coprime b) : mass (a*b) = mass a * mass b := by
  simp [mass, Nat.totient_mul h, mul_comm]

lemma divisor_mass {q : ℕ} (hq : Squarefree q) :
    ∑ e ∈ q.divisors, mass e = (q : ℝ) / q.totient := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hphi : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  apply (eq_div_iff hphi).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ e ∈ q.divisors, ((q/e).totient : ℝ) := by
      apply sum_congr rfl
      intro e he
      have hed := Nat.dvd_of_mem_divisors he
      have he0 := Nat.pos_of_mem_divisors he
      have hmul := Nat.div_mul_cancel hed
      have hc := Nat.coprime_of_squarefree_mul (show Squarefree (q/e * e) by simpa [hmul])
      have hφ : (q.totient : ℝ) = (q/e).totient * (e.totient : ℝ) := by
        exact_mod_cast (show q.totient = (q/e).totient * e.totient from (congrArg Nat.totient hmul).symm.trans (Nat.totient_mul hc))
      rw [hφ]
      unfold mass
      field_simp [show (e.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr he0).ne']
    _ = q := by exact_mod_cast ((Nat.sum_div_divisors q Nat.totient).trans (Nat.sum_totient q))

/-- Multiply each selected integer by every divisor of q. The gcd with q recovers
that divisor, so all products are distinct. -/
theorem coprime_mass_le {q Y Z : ℕ} (hq : Squarefree q) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ Y ∧ Squarefree k ∧ k.Coprime q) (hYZ : Y*q ≤ Z) :
    (∑ k ∈ s, mass k) * ((q : ℝ) / q.totient) ≤ selberg Z := by
  classical
  let t := s ×ˢ q.divisors
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  have ht {k e : ℕ} (h : (k,e) ∈ t) := Finset.mem_product.mp h
  have hinj : Set.InjOn f (↑t) := by
    rintro ⟨k,e⟩ hx ⟨l,a⟩ hy h
    obtain ⟨hk,he⟩ := ht hx
    obtain ⟨hl,ha⟩ := ht hy
    have heq : e = a := by
      change k * e = l * a at h
      simpa [Nat.gcd_mul_of_coprime_of_dvd (hs k hk).2.2.2 (Nat.dvd_of_mem_divisors he),
        Nat.gcd_mul_of_coprime_of_dvd (hs l hl).2.2.2 (Nat.dvd_of_mem_divisors ha)] using
        congrArg (fun j => Nat.gcd j q) h
    subst a
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors he) h) rfl
  have hsub : t.image f ⊆ squarefreeUpTo Z := by
    intro j hj
    obtain ⟨⟨k,e⟩,hz,rfl⟩ := mem_image.mp hj
    obtain ⟨hk,he⟩ := ht hz
    obtain ⟨hk0,hkY,hks,hkc⟩ := hs k hk
    have hed := Nat.dvd_of_mem_divisors he
    have hc := hkc.of_dvd_right hed
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk0 (Nat.pos_of_mem_divisors he),
      (Nat.mul_le_mul hkY (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) hed)).trans hYZ⟩,
      (Nat.squarefree_mul hc).mpr ⟨hks,hq.squarefree_of_dvd hed⟩⟩
  rw [← divisor_mass hq, Finset.sum_mul_sum]
  calc
    _ = ∑ z ∈ t, mass (f z) := by
      rw [Finset.sum_product]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro e he
      exact (mass_mul ((hs k hk).2.2.2.of_dvd_right (Nat.dvd_of_mem_divisors he))).symm
    _ = ∑ k ∈ t.image f, mass k := (Finset.sum_image hinj).symm
    _ ≤ selberg Z := sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold mass; positivity)


noncomputable def conductorWeight (n D r : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n ∧ r ∣ d),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d / d.totient

/-- The factor φ(r) cancels uniformly even for conductors with many prime factors.
If r is even, has a square factor, or shares a factor with n, the left side vanishes. -/
theorem conductor_weight_le {n D r : ℕ} (hn : Even n) :
    conductorWeight n D r * (2*r : ℕ) ≤ Real.log D * selberg (2*D) := by
  classical
  let u := (Icc 1 D).filter (fun d => d.Coprime n ∧ r ∣ d)
  let t := u.filter Squarefree
  have hre : conductorWeight n D r = ∑ d ∈ t, Real.log d * mass d := by
    unfold conductorWeight
    change (∑ d ∈ u, _) = _
    dsimp [t]
    conv_rhs => rw [Finset.sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases h : Squarefree d
    · simp [h, mass, div_eq_mul_inv]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h, h]
  have ht {d : ℕ} (hd : d ∈ t) :
      0 < d ∧ d ≤ D ∧ d.Coprime n ∧ r ∣ d ∧ Squarefree d := by
    obtain ⟨hu,hs⟩ := mem_filter.mp hd
    obtain ⟨hI,hc,hr⟩ := mem_filter.mp hu
    exact ⟨(mem_Icc.mp hI).1,(mem_Icc.mp hI).2,hc,hr,hs⟩
  by_cases hne : t.Nonempty
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨hj0,_,hjc,hrj,hjs⟩ := ht hj
    have hr0 := Nat.pos_of_dvd_of_pos hrj hj0
    have hrs := hjs.squarefree_of_dvd hrj
    have hr2 := (hjc.of_dvd_left hrj).of_dvd_right hn.two_dvd
    have hrOdd := hr2.odd_of_right
    have h2r := (Nat.squarefree_mul hr2.symm).mpr ⟨Nat.prime_two.squarefree,hrs⟩
    let s := t.image (fun d => d/r)
    have hde {d : ℕ} (hd : d ∈ t) : d/r*r = d := Nat.div_mul_cancel (ht hd).2.2.2.1
    have hkc {d : ℕ} (hd : d ∈ t) : (d/r).Coprime r :=
      Nat.coprime_of_squarefree_mul (show Squarefree (d/r*r) by rw [hde hd]; exact (ht hd).2.2.2.2)
    have hs : ∀ k ∈ s, 0 < k ∧ k ≤ D/r ∧ Squarefree k ∧ k.Coprime (2*r) := by
      intro k hk
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
      obtain ⟨hd0,hdD,hdc,hrd,hds⟩ := ht hd
      have hkd : d/r ∣ d := Nat.div_dvd_of_dvd hrd
      exact ⟨Nat.pos_of_dvd_of_pos hkd hd0, Nat.div_le_div_right hdD,
        hds.squarefree_of_dvd hkd, ((hdc.of_dvd_left hkd).of_dvd_right hn.two_dvd).mul_right (hkc hd)⟩
    have hsize : D/r*(2*r) ≤ 2*D := by
      rw [show D/r*(2*r) = 2*(D/r*r) by ring]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self D r)
    have hmass := coprime_mass_le h2r s hs hsize
    have hinj : Set.InjOn (fun d : ℕ => d/r) (↑t) := by
      intro d hd e he h
      exact (hde hd).symm.trans ((congrArg (fun z => z*r) h).trans (hde he))
    have hsum : (∑ d ∈ t, mass d) = (∑ k ∈ s, mass k) * mass r := by
      dsimp [s]
      rw [sum_image hinj, sum_mul]
      apply sum_congr rfl
      intro d hd
      exact ((congrArg mass (hde hd)).symm.trans (mass_mul (hkc hd)))
    have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg D
    have hbound : conductorWeight n D r ≤ Real.log D * (∑ d ∈ t, mass d) := by
      rw [hre, mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 := (ht hd).1
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hd0)
        (by exact_mod_cast (ht hd).2.1)) (by unfold mass; positivity)
    rw [Nat.totient_two_mul_of_odd hrOdd] at hmass
    calc
      _ ≤ (Real.log D * ∑ d ∈ t, mass d) * (2*r : ℕ) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = Real.log D * ((∑ k ∈ s, mass k) * ((2*r : ℕ) / (r.totient : ℝ))) := by
        rw [hsum]; unfold mass; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hlog
  · rw [hre, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_mul]
    apply mul_nonneg (Real.log_natCast_nonneg D)
    unfold selberg
    exact sum_nonneg (by intros; unfold mass; positivity)

#print axioms GoldbachConductor.conductor_weight_le
end GoldbachConductor
