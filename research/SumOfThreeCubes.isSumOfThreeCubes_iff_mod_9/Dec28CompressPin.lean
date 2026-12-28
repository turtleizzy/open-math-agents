import Dec28CompressRegular
import Dec28CompressExceptional

/-! Impose a primitive specialization whenever the level has a square divisor. -/
namespace ThreeCubesResearch.Compress

variable {n m a b j a' b' j' : ℤ} {p : ℕ}

def Pin (p : ℕ) (a b j : ℤ) : Prop :=
  ¬(p:ℤ)∣a*b*j ∧ (p=2 → 4∣L a b j)

structure Row (n m a b j : ℤ) : Prop where
  eq : scaled a b j ≡ 108*n [ZMOD m^2]
  pin : ∀ p : ℕ, p.Prime → (p:ℤ)∣m → (p:ℤ)^2∣n → Pin p a b j

theorem L_move (e : a ≡ a' [ZMOD m]) (f : b ≡ b' [ZMOD m]) (g : j ≡ j' [ZMOD m]) :
    L a b j ≡ L a' b' j' [ZMOD m] :=
  (Int.ModEq.refl 1).add (((e.mul f).mul (g.pow 2)).pow 3)

theorem Row.move (h : Row n m a b j) (e : a ≡ a' [ZMOD m^2])
    (f : b ≡ b' [ZMOD m^2]) (g : j ≡ j' [ZMOD m^2]) : Row n m a' b' j' := by
  have l := L_move e f g
  have r := (e.mul l).mul (l.add (Int.ModEq.refl 1))
  refine ⟨((((f.pow 3).mul_left 108).mul l).sub (r.pow 3)).symm.trans h.eq,?_⟩
  intro p hp d dv
  have u := h.pin p hp d dv
  have dp := pow_dvd_pow_of_dvd d 2
  refine ⟨?_,?_⟩
  · have v := ((e.mul f).mul g).of_dvd (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) dp)
    intro de
    exact u.1 (by simpa using dvd_sub de v.dvd)
  intro t
  have d' : 4∣m^2 := by subst p;exact dp
  exact by simpa using dvd_add (u.2 t) (l.of_dvd d').dvd

theorem of_regular (k : ℕ) (hn : ¬(p:ℤ)^2∣n) (e : b^3-2*a^3 ≡ n [ZMOD (p:ℤ)^k]) :
    scaled (3*a) b 0 ≡ 108*n [ZMOD (p:ℤ)^k] ∧ ((p:ℤ)^2∣n → Pin p (3*a) b 0) := by
  rw [normalize_zero]
  exact ⟨e.mul_left _,fun h => (hn h).elim⟩

theorem at_power (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (hp : p.Prime) (k : ℕ) :
    ∃ a b j, scaled a b j ≡ 108*n [ZMOD (p:ℤ)^k] ∧ ((p:ℤ)^2∣n → Pin p a b j) := by
  by_cases h2 : p=2
  · subst p
    by_cases h : 4∣n
    · obtain ⟨a,e,r,u⟩ := at_two h k
      exact ⟨a,1,1,e,fun _ => ⟨by simpa using r,fun _ => u⟩⟩
    obtain ⟨b,c,e⟩ := two_regular h k
    exact ⟨_,_,_,of_regular k (by simpa using h) e⟩
  by_cases h3 : p=3
  · subst p
    by_cases h : 9∣n
    · obtain ⟨a,e,r⟩ := at_three h k
      exact ⟨a,1,1,e,fun _ => ⟨by simpa using r,fun g => (h2 g).elim⟩⟩
    obtain ⟨b,c,e⟩ := three_regular ha h k
    exact ⟨_,_,_,of_regular k (by simpa using h) e⟩
  by_cases h : (p:ℤ)∣n
  · obtain ⟨a,e,r⟩ := at_prime hp h2 h3 h k
    exact ⟨a,1,1,e,fun _ => ⟨by simpa using r,fun g => (h2 g).elim⟩⟩
  obtain ⟨b,c,e⟩ := good_regular hp h2 h3 h k
  exact ⟨_,_,_,of_regular k (fun z => h (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) z)) e⟩

#print axioms at_power

end ThreeCubesResearch.Compress
