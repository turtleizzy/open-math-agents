import Dec28SixOrdinary
import Dec28SixTwo
import Dec28SixThree
import Dec28SixNecessary

/-! The local test is independent of the free parameter. -/
namespace ThreeCubesResearch.Sixth

variable {n j : ℤ}

theorem local_iff (n j : ℤ) : Local n j ↔ Good n := by
  refine ⟨Local.good,?_⟩
  intro h p hp k
  by_cases h2 : p=2
  · subst p
    exact at_two h k
  by_cases h3 : p=3
  · subst p
    exact at_three h k
  have h5 : 5≤p := by
    have t : ∀ i : Fin 5, i.val.Prime → i.val=2 ∨ i.val=3 := by decide
    by_contra u
    exact (t ⟨p,by omega⟩ hp).elim h2 h3
  by_cases hd : (p:ℤ)∣n
  · exact at_original h hp h5 hd k
  by_cases hw : (p:ℤ)∣W n j
  · exact at_moving hp hw k
  exact at_ordinary hp h5 hd hw k

structure Row (n j M c d : ℤ) : Prop where
  eq : bin n j c d ≡ n [ZMOD M]
  pin : ∀ p : ℕ, p.Prime → (p:ℤ)∣M → (p:ℤ)∣n → ¬(p:ℤ)∣c

variable {M c d u v : ℤ}

theorem Row.move (h : Row n j M c d) (e : u ≡ c [ZMOD M]) (f : v ≡ d [ZMOD M]) :
    Row n j M u v := by
  refine ⟨(bin_move e f).trans h.eq,?_⟩
  intro p hp dv dn du
  apply h.pin p hp dv dn
  simpa using dvd_add du (e.of_dvd dv).dvd

theorem simultaneous (h : Good n) (M : ℕ) (hm : M≠0) :
    ∃ c d, Row n j M c d := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    refine ⟨0,0,⟨by simp [Int.modEq_iff_dvd],?_⟩⟩
    intro p hp dv
    exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_one (by simpa using dv))).elim
  | prime_pow p k hp hk =>
    obtain ⟨c,d,e,v⟩ := (local_iff n j).mpr h p hp k
    rw [Nat.cast_pow]
    refine ⟨c,d,⟨e,?_⟩⟩
    intro q hq dv
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (show q∣p^k by exact_mod_cast dv))
    subst q
    exact v
  | coprime x y hx hy cp ihx ihy =>
    obtain ⟨a,b,g⟩ := ihx (by omega)
    obtain ⟨c,d,l⟩ := ihy (by omega)
    obtain ⟨u,e,f⟩ := NormLift.crt cp.isCoprime a c
    obtain ⟨v,e',f'⟩ := NormLift.crt cp.isCoprime b d
    have t := g.move e.symm e'.symm
    have w := l.move f.symm f'.symm
    rw [Nat.cast_mul]
    refine ⟨u,v,⟨NormLift.combine cp.isCoprime t.eq w.eq,?_⟩⟩
    intro p hp dv
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).elim (t.pin p hp) (w.pin p hp)

#print axioms local_iff
#print axioms simultaneous

end ThreeCubesResearch.Sixth
