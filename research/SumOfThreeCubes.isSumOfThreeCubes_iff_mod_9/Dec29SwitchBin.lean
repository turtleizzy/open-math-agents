import Dec29SpliceCut

/-! A finite selection of divisors at one prime covers all the sizes up to a given power. -/
namespace ThreeCubesResearch.Switch

open Finset

variable {p L Y G : ℕ}

theorem bin (hp : p.Prime) (y : 1< Y) (L : ℕ) :
    ∃ S : Finset ℕ, S.card≤ L+1 ∧
      ∀ G : ℕ, 0< G → G≤ Y^L →
      ∃ (d : ℕ), d∈S ∧ ∃ g w : ℕ, G=d*g*w ∧ p.Coprime g ∧ w≤ Y := by
  let t := Nat.log p Y + 1
  let F (i : ℕ) := p^(t*i)
  have r : 0< t := by unfold t; omega
  refine ⟨(Finset.range (L+1)).image F,card_image_le.trans (by simp),fun G pg bg => ?_⟩
  obtain ⟨g,b,eq,c,k,a⟩ := Splice.separate p G pg
  obtain ⟨h,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp a
  have pos := hp.pos
  have gp : 0< g := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at eq;omega)
  have u : h≤ t*L := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    rw [pow_mul]
    exact (Nat.le_mul_of_pos_left _ gp).trans (eq.le.trans (bg.trans (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self hp.one_lt Y).le L)))
  have v : h/t≤ L := by
    apply le_of_mul_le_mul_left _ r
    exact (Nat.mul_div_le h t).trans u
  refine ⟨F (h/t),mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le v),rfl⟩,
    g,p^(h%t),?_,c,?_⟩
  · unfold F
    rw [←eq,mul_comm (p^(t*(h/t))),mul_assoc,←pow_add,Nat.div_add_mod]
  · have w := Nat.mod_lt h r
    exact (Nat.pow_le_pow_right pos (show h%t≤ Nat.log p Y from Nat.le_of_lt_succ w)).trans
      (Nat.pow_log_le_self _ (by omega))

#print axioms bin

end ThreeCubesResearch.Switch
