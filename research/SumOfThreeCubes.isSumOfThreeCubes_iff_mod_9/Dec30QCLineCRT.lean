import Dec30QCLineSeed
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin

/-! A residue selector with an arbitrary lower bound and an auxiliary avoidance set. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {s : Finset ℕ}

theorem choose_res (hs : ∀ p ∈ s, p.Prime) {q : ℕ → ℕ}
    (hq : ∀ p ∈ s, ∃ k, q p=p^k) (r : ∀ p, ZMod (q p)) (l : ℕ) :
    ∃ a : ℤ, (l:ℤ)<a ∧ ∀ p ∈ s, (a:ZMod (q p))=r p := by
  have hz : ∀ p ∈ s, q p ≠ 0 := by
    intro p hp
    obtain ⟨k,e⟩ := hq p hp
    rw [e]
    exact pow_ne_zero _ (hs p hp).ne_zero
  have cp : (s:Set ℕ).Pairwise (Function.onFun Nat.Coprime q) := by
    intro p hp t ht h
    obtain ⟨i,hi⟩ := hq p hp
    obtain ⟨j,hj⟩ := hq t ht
    change Nat.Coprime (q p) (q t)
    rw [hi,hj]
    exact (((Nat.coprime_primes (hs p hp) (hs t ht)).mpr h).pow_left i).pow_right j
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) q s hz cp
  let f := ∏ p ∈ s, q p
  have hf : 0<f := Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (hz p hp))
  refine ⟨(b+(l+1)*f:ℕ),?_,?_⟩
  · exact_mod_cast (show l<b+(l+1)*f by have := Nat.le_mul_of_pos_right (l+1) hf; omega)
  · intro p hp
    let : NeZero (q p) := ⟨hz p hp⟩
    have h : (b:ZMod (q p))=(r p).val := (ZMod.natCast_eq_natCast_iff ..).mpr (hb p hp)
    have h₀ : (f:ZMod (q p))=0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr (Finset.dvd_prod_of_mem q hp)
    push_cast
    rw [h,h₀,mul_zero,add_zero,ZMod.natCast_zmod_val]

theorem choose_dir (hs : ∀ p ∈ s, p.Prime) (r : ∀ p, ZMod (modulus p))
    (l : ℕ) (c : ℤ) (hc : c ≠ 0) (aux : ℕ → ℤ) :
    ∃ a : ℤ, (l:ℤ)<a ∧ (∀ p ∈ s, (a:ZMod (modulus p))=r p) ∧
      ∀ p, p.Prime → p ∉ s → (c:ZMod p)=0 → (a:ZMod p)=aux p := by
  let t := s ∪ c.natAbs.primeFactors
  have ht : ∀ p ∈ t, p.Prime := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hs p) Nat.prime_of_mem_primeFactors
  have hq : ∀ p ∈ t, ∃ k, modulus p=p^k := by
    intro p _
    unfold modulus
    split
    · exact ⟨3,rfl⟩
    · exact ⟨1,(pow_one p).symm⟩
  obtain ⟨a,ha,hb⟩ := choose_res ht hq (fun p => if p ∈ s then r p else (aux p:ZMod (modulus p))) l
  refine ⟨a,ha,?_,?_⟩
  · intro p hp
    simpa [hp] using hb p (Finset.mem_union_left _ hp)
  · intro p pp hp h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have j := Nat.mem_primeFactors.mpr ⟨pp,Int.natCast_dvd.mp d,mt Int.natAbs_eq_zero.mp hc⟩
    apply reduce (projects p)
    simpa [hp] using hb p (Finset.mem_union_right _ j)

theorem pair_cop {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → (a:ZMod p)=0 → (b:ZMod p)≠0) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hc
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd hc
  have f := Int.natCast_dvd_natCast.mpr d
  exact h p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans f (Int.gcd_dvd_left a b)))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans f (Int.gcd_dvd_right a b)))

#print axioms choose_res
#print axioms choose_dir
#print axioms pair_cop

end Line

end ThreeCubesResearch.QC
