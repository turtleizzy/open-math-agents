import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Minimal represented sixth-power multiples and the size of a residue-class cover. -/
namespace ThreeCubesResearch.MinimalSixthTwists
open SumOfThreeCubes

theorem cube_cofactor (a : ℤ) : IsSumOfThreeCubes (72*a^3) :=
  ⟨4*a,2*a,0,by ring⟩

def twist (m : ℤ) (d : ℕ) := (d:ℤ)^6*m

theorem of_represented {m : ℤ} (h : IsSumOfThreeCubes m) (d : ℕ) :
    IsSumOfThreeCubes (twist m d) := by
  obtain ⟨x,y,z,h⟩ := h
  exact ⟨(d:ℤ)^2*x,(d:ℤ)^2*y,(d:ℤ)^2*z,by unfold twist; rw [h]; ring⟩

/-- Every proper divisor of the chosen multiplier gives an unrepresented level. -/
theorem minimal_multiplier {m : ℤ} {D : ℕ} (hD : 0<D)
    (no : ¬IsSumOfThreeCubes m) (yes : IsSumOfThreeCubes (twist m D)) :
    ∃ d : ℕ, 1<d ∧ d∣D ∧ IsSumOfThreeCubes (twist m d) ∧
      ∀ q : ℕ, q∣d → q<d → ¬IsSumOfThreeCubes (twist m q) := by
  classical
  have found : ∃ q : ℕ, q∣D ∧ IsSumOfThreeCubes (twist m q) := ⟨D,dvd_refl _,yes⟩
  obtain ⟨hd,hy⟩ := Nat.find_spec found
  have pos := Nat.pos_of_dvd_of_pos hd hD
  have h1 : Nat.find found ≠ 1 := by
    intro e
    have hy1 := (congrArg (fun q => IsSumOfThreeCubes (twist m q)) e).mp hy
    exact no (by simpa [twist] using hy1)
  exact ⟨Nat.find found,by omega,hd,hy,fun q hqd hlt hq =>
    Nat.find_min found hlt ⟨hqd.trans hd,hq⟩⟩

/-- Every prime of a minimal multiplier gives a failed cancellation at its cofactor. -/
theorem failed_prime_at {m : ℤ} {d p : ℕ} (hd : 1<d) (hp : p.Prime) (hpd : p∣d)
    (yes : IsSumOfThreeCubes (twist m d))
    (minimal : ∀ q : ℕ, q∣d → q<d → ¬IsSumOfThreeCubes (twist m q)) :
    ∃ q : ℕ, d=p*q ∧ ¬IsSumOfThreeCubes (twist m q) ∧
      IsSumOfThreeCubes ((p:ℤ)^6*twist m q) := by
  obtain ⟨q,eq⟩ := hpd
  have hq : 0<q := by
    by_contra! hz
    have : q=0 := by omega
    simp [eq,this] at hd
  refine ⟨q,eq,minimal q (eq ▸ dvd_mul_left _ _)
    (eq ▸ lt_mul_of_one_lt_left hq hp.one_lt),?_⟩
  simpa [twist,eq,mul_pow,mul_assoc] using yes

/-- From at most k distinct factors, a cancellation fails on a product of fewer
than k smaller factors. Primality and lower cutoffs are inherited from the input set. -/
theorem smaller_cofactor {m : ℤ} (no : ¬IsSumOfThreeCubes m) (s : Finset ℕ)
    (yes : IsSumOfThreeCubes (twist m (s.prod id))) :
    ∃ p ∈ s, ∃ t : Finset ℕ, t ⊆ s.erase p ∧ t.card<s.card ∧
      (∀ r ∈ t, r<p) ∧ ¬IsSumOfThreeCubes (twist m (t.prod id)) ∧
      IsSumOfThreeCubes ((p:ℤ)^6*twist m (t.prod id)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain empty | ne := s.eq_empty_or_nonempty
    · subst s
      exact (no (by simpa [twist] using yes)).elim
    let p := s.max' ne
    have hp : p ∈ s := s.max'_mem ne
    let t := s.erase p
    have proper : t ⊂ s := Finset.erase_ssubset hp
    have small := Finset.card_lt_card proper
    by_cases hy : IsSumOfThreeCubes (twist m (t.prod id))
    · obtain ⟨r,hr,v,hv,hc,rest⟩ := ih t proper hy
      refine ⟨r,Finset.mem_of_mem_erase hr,v,?_,hc.trans small,rest⟩
      intro x hx
      obtain ⟨hne,hxt⟩ := Finset.mem_erase.mp (hv hx)
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_of_mem_erase hxt⟩
    · refine ⟨p,hp,t,Finset.Subset.rfl,small,
        fun _ hr => s.lt_max'_of_mem_erase_max' ne hr,hy,?_⟩
      have prod : p*t.prod id = s.prod id := Finset.mul_prod_erase s id hp
      rw [← prod] at yes
      simpa [twist,mul_pow,mul_assoc] using yes

/-- Each modulus covers at most four remainders, with at most X/Y+1 quotients each. -/
theorem four_residue_cover {X Y : ℕ} (hY : 0<Y) (indices moduli : Finset ℕ)
    (roots : ℕ → Finset ℕ) (hX : ∀ u ∈ indices, u≤X)
    (hroots : ∀ p ∈ moduli, (roots p).card≤4)
    (cover : ∀ u ∈ indices, ∃ p ∈ moduli, Y≤p ∧ u%p ∈ roots p) :
    indices.card ≤ moduli.card*(4*(X/Y+1)) := by
  classical
  let cells (p : ℕ) := ((roots p) ×ˢ Finset.range (X/Y+1)).image
    (fun ij : ℕ × ℕ => ij.1+p*ij.2)
  have subset : indices ⊆ moduli.biUnion cells := by
    intro u hu
    obtain ⟨p,hp,hy,hr⟩ := cover u hu
    have hq : u/p ≤ X/Y :=
      (show u/p ≤ X/p from Nat.div_le_div_right (hX u hu)).trans (Nat.div_le_div_left hy hY)
    refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨(u%p,u/p),?_,?_⟩⟩
    · exact Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr (by omega)⟩
    · exact Nat.mod_add_div u p
  apply (Finset.card_le_card subset).trans
  apply Finset.card_biUnion_le_card_mul
  intro p hp
  exact Finset.card_image_le.trans (by
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (hroots p hp))

#print axioms minimal_multiplier
#print axioms failed_prime_at
#print axioms smaller_cofactor
#print axioms four_residue_cover
end ThreeCubesResearch.MinimalSixthTwists
