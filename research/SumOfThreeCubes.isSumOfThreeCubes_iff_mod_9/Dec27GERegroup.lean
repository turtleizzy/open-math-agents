import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! The exact regrouping used by the split-prime detector. -/
namespace ThreeCubesResearch.Dec27GE.Split

abbrev Small (Z : ℕ) := {a : ℕ // 0 < a ∧ ∀ p, Nat.Prime p → p ∣ a → p ≤ Z}
abbrev Large (Z : ℕ) := {b : ℕ // 0 < b ∧ ∀ p, Nat.Prime p → p ∣ b → Z < p}

theorem split (Z n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, a*b = n ∧ (∀ p, Nat.Prime p → p ∣ a → p ≤ Z) ∧
      (∀ p, Nat.Prime p → p ∣ b → Z < p) := by
  induction n using Nat.recOnMul with
  | zero => exact (lt_irrefl 0 hn).elim
  | one => exact ⟨1,1,rfl,fun _ hp hd => (hp.not_dvd_one hd).elim,
      fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  | prime p hp =>
    by_cases hz : p ≤ Z
    · refine ⟨p,1,mul_one p,?_,fun _ h d => (h.not_dvd_one d).elim⟩
      intro q hq hd
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
    · refine ⟨1,p,one_mul p,fun _ h d => (h.not_dvd_one d).elim,?_⟩
      intro q hq hd
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
      exact lt_of_not_ge hz
  | mul r s hr hs =>
    obtain ⟨a,b,hab,ha,hb⟩ := hr (Nat.pos_of_mul_pos_right hn)
    obtain ⟨c,d,hcd,hc,hd⟩ := hs (Nat.pos_of_mul_pos_left hn)
    refine ⟨a*c,b*d,by rw [mul_mul_mul_comm,hab,hcd],?_,?_⟩
    · exact fun p hp h => (hp.dvd_or_dvd h).elim (ha p hp) (hc p hp)
    · exact fun p hp h => (hp.dvd_or_dvd h).elim (hb p hp) (hd p hp)

theorem coprime {Z : ℕ} (b : Large Z) (a : Small Z) : Nat.Coprime b.val a.val := by
  apply Nat.coprime_of_dvd
  exact fun p hp hpb hpa => not_le_of_gt (b.property.2 p hp hpb) (a.property.2 p hp hpa)

def assemble (Z : ℕ) (p : Large Z × Small Z) : {n : ℕ // 0 < n} :=
  ⟨p.1.val * p.2.val, Nat.mul_pos p.1.property.1 p.2.property.1⟩

theorem assemble_bijective (Z : ℕ) : Function.Bijective (assemble Z) := by
  constructor
  · rintro ⟨b,a⟩ ⟨d,c⟩ h
    have he : b.val * a.val = d.val * c.val := congrArg Subtype.val h
    have hbd : b.val = d.val := by
      apply Nat.dvd_antisymm
      · exact (coprime b c).dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_right ..)
      · exact (coprime d a).dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_right ..)
    have hac : a.val = c.val := Nat.eq_of_mul_eq_mul_left b.property.1 (by rw [he,hbd])
    exact Prod.ext (Subtype.ext hbd) (Subtype.ext hac)
  · rintro ⟨n,hn⟩
    obtain ⟨a,b,rfl,ha,hb⟩ := split Z n hn
    exact ⟨(⟨b,Nat.pos_of_mul_pos_left hn,hb⟩,⟨a,Nat.pos_of_mul_pos_right hn,ha⟩),
      Subtype.ext (mul_comm b a)⟩

/-- The local root counts on the small-prime part are fixed by the marks.
Absolute convergence and that factorization are the inputs. -/
theorem regroup (Z : ℕ) (ρ c k : ℕ → ℝ)
    (hs : Summable (fun n : {n : ℕ // 0 < n} => ρ n.val * k n.val))
    (hm : ∀ b : Large Z, ∀ a : Small Z, ρ (b.val*a.val) = ρ b.val * c a.val) :
    (∑' n : {n : ℕ // 0 < n}, ρ n.val * k n.val) =
      ∑' b : Large Z, ρ b.val * ∑' a : Small Z, c a.val * k (b.val*a.val) := by
  let e := Equiv.ofBijective (assemble Z) (assemble_bijective Z)
  let f := fun n : {n : ℕ // 0 < n} => ρ n.val * k n.val
  have h : Summable (fun p => f (e p)) := hs.comp_injective e.injective
  rw [← e.tsum_eq f,h.tsum_prod]
  refine tsum_congr fun b => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change ρ (b.val*a.val) * k (b.val*a.val) = _
  rw [hm b a,mul_assoc]

#print axioms split
#print axioms assemble_bijective
#print axioms regroup

end ThreeCubesResearch.Dec27GE.Split
