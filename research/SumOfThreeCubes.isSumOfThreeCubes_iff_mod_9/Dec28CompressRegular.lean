import Dec28CompressBase

/-! The binary specialization covers all ordinary unit cases and the remaining classes at two and three. -/
namespace ThreeCubesResearch.Compress

open CubicReturn.Line

variable {n : ℤ} {p : ℕ}

theorem odd_cube (h : ¬2∣n) (k : ℕ) : ∃ x : ℤ, x^3 ≡ n [ZMOD (2:ℤ)^k] := by
  obtain ⟨x,hx⟩ := cube_regular 2 1 n 1 (by decide) (by norm_num;omega) k
  exact ⟨x,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using hx))⟩

theorem two_regular (h : ¬4∣n) (k : ℕ) :
    ∃ b c : ℤ, b^3-2*c^3 ≡ n [ZMOD (2:ℤ)^k] := by
  by_cases even : 2∣n
  · obtain ⟨u,hu⟩ := even
    obtain ⟨x,hx⟩ := odd_cube (n:= -u) (by omega) k
    exact ⟨0,x,by convert hx.mul_left (-2) using 1 <;> simp;omega⟩
  obtain ⟨x,hx⟩ := odd_cube even k
  exact ⟨x,0,by simpa using hx⟩

theorem three_regular (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (h : ¬9∣n) (k : ℕ) :
    ∃ b c : ℤ, b^3-2*c^3 ≡ n [ZMOD (3:ℤ)^k] := by
  obtain ⟨a,t,hu,e⟩ := BinaryRoot.pair_three ha
  obtain ⟨d,hd⟩ := (e.resolve_left (fun v => h v.1)).2.dvd
  obtain ⟨x,hx⟩ := cube_three (-2) (n-t^3) a
    (fun f => hu (Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd f).resolve_left (by decide))))
    ⟨d,by linear_combination hd⟩ k
  refine ⟨t,x,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  convert hx using 1
  ring

theorem good_regular (hp : p.Prime) (h2 : p≠2) (h3 : p≠3) (h : ¬(p:ℤ)∣n) (k : ℕ) :
    ∃ b c : ℤ, b^3-2*c^3 ≡ n [ZMOD (p:ℤ)^k] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv : (n:ZMod p) ≠ 0 := CRSplit.cast_ne h
  have hs : ResidualPadic.Smooth (-2) n p := by
    by_cases H : 11≤p
    · apply ResidualPadic.regular H _ hv
      simpa using ResidualPadic.prime_ne_zero Nat.prime_two h2
    have ht : p=5 ∨ p=7 := by
      have eq : ∀ l : Fin 11, l.val.Prime → l.val≠2 → l.val≠3 → l.val=5 ∨ l.val=7 :=
        by decide
      exact eq ⟨p,by omega⟩ hp h2 h3
    unfold ResidualPadic.Smooth
    push_cast
    have aq (q : ℕ) (hq : q=5 ∨ q=7) :
        ∀ V : ZMod q, V≠0 → ∃ x y : ZMod q,
          x^3+ -2*y^3=V ∧ (3*x^2≠0 ∨ 3* -2*y^2≠0) := by
      rcases hq with rfl|rfl <;> decide
    exact aq p ht n hv
  obtain ⟨x,y,e⟩ := ResidualPadic.lift hs
  let f : ℤ_[p] →+* ZMod (p^k) := PadicInt.toZModPow k
  refine ⟨(f x).val,(f y).val,?_⟩
  rw [←Nat.cast_pow,←ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simpa [map_ofNat,sub_eq_add_neg] using congrArg f e

#print axioms good_regular

end ThreeCubesResearch.Compress
