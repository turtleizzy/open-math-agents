import SquarefreeCubicSieveBounds
import SquarefreeCubicParameters

/-! # Primitive squarefree values of an irreducible binary cubic

Given coprime endpoint coefficients, the squarefree value can also avoid every
prime in a prescribed finite set. The proof uses a finite grid, elementary
congruences and separation of reduced fractions. Its only hypotheses concern
the four coefficients of the form.
-/

namespace ThreeCubesResearch.SquarefreeCubicSieve

open Finset PrimeDenominatorForms SquarefreeCubicSpacing SquarefreeCubicGrid
  SquarefreeCubicSieveBounds SquarefreeCubicParameters

private theorem sieve_margin {k K W M T H : ℕ} (hk : 16 * k ≤ K)
    (hw : 256 * k * M ^ 2 ≤ W) (hm : 0 < M) (ht : 16 * k * H ≤ T) (htp : 0 < T) :
    let Y := T ^ 2
    (4*k) * (Y ^ 2 / K) + ((3*k) * (H * T ^ 3) + (4*k) * (8 * (M * Y) ^ 2 / W)) < Y ^ 2 := by
  intro Y
  have a : (16*k) * (Y ^ 2 / K) ≤ Y ^ 2 :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have b : (32*k) * (8 * (M * Y) ^ 2 / W) ≤ Y ^ 2 := by
    apply (Nat.mul_le_mul_left_iff (show 0 < 8 * M ^ 2 by positivity)).mp
    calc
      _ = (256 * k * M ^ 2) * (8 * (M * Y) ^ 2 / W) := by ring
      _ ≤ W * (8 * (M * Y) ^ 2 / W) := Nat.mul_le_mul_right _ hw
      _ ≤ 8 * (M * Y) ^ 2 := Nat.mul_div_le _ _
      _ = _ := by ring
  have c : (16*k) * (H * T ^ 3) ≤ Y ^ 2 := calc
    _ = (16 * k * H) * T ^ 3 := by ring
    _ ≤ T * T ^ 3 := Nat.mul_le_mul_right _ ht
    _ = _ := by dsimp [Y]; ring
  have hy : 0 < Y ^ 2 := by dsimp [Y]; positivity
  simp only [Nat.mul_assoc] at a b c ⊢
  omega

/-- A choice of box sizes satisfying both finite-sieve error estimates. -/
theorem sizes_weighted (k C K M : ℕ) (hk : 16*k ≤ K) (hm : 0 < M) :
    ∃ W Y P : ℕ, K ≤ W ∧ 0 < Y ∧
      (∀ p : ℕ, p.Prime → p ≤ W → p ^ 2 ∣ Y) ∧
      2 * (M * Y) ≤ P ∧ C * (2 * (M * Y)) ^ 3 ≤ P ^ 2 ∧
      (4*k) * (Y ^ 2 / K) + ((3*k) * P + (4*k) * (8 * (M * Y) ^ 2 / W)) < Y ^ 2 := by
  let W := K + 256 * k * M ^ 2 + 1
  let H := C * (2 * M) ^ 3 + 2 * M + 1
  let T := W.factorial * (16 * k * H + 1)
  have ht : 0 < T := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have htH : 16 * k * H ≤ T := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  refine ⟨W, T ^ 2, H * T ^ 3, by dsimp [W]; omega, pow_pos ht _, ?_, ?_, ?_,
    sieve_margin hk (by dsimp [W]; omega) hm htH ht⟩
  · intro p hp pw
    exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (hp.dvd_factorial.mpr pw) (16 * k * H + 1)) 2
  · calc
      _ = (2 * M) * T ^ 2 := by ring
      _ ≤ H * T ^ 3 := Nat.mul_le_mul (by dsimp [H]; omega) (Nat.pow_le_pow_right ht (by decide))
  · calc
      _ = (C * (2 * M) ^ 3) * (T ^ 3) ^ 2 := by ring
      _ ≤ H ^ 2 * (T ^ 3) ^ 2 := Nat.mul_le_mul_right _ <|
        (show C * (2 * M) ^ 3 ≤ H by dsimp [H]; omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      _ = _ := by ring

theorem sizes (C K M : ℕ) (hk : 16 ≤ K) (hm : 0 < M) :
    ∃ W Y P : ℕ, K ≤ W ∧ 0 < Y ∧
      (∀ p : ℕ, p.Prime → p ≤ W → p ^ 2 ∣ Y) ∧
      2 * (M * Y) ≤ P ∧ C * (2 * (M * Y)) ^ 3 ≤ P ^ 2 ∧
      4 * (Y ^ 2 / K) + (3 * P + 4 * (8 * (M * Y) ^ 2 / W)) < Y ^ 2 := by
  simpa using sizes_weighted 1 C K M (by simpa using hk) hm

theorem select_grid {a b c d : ℤ} {K M A B W Y P : ℕ}
    (hk : 0 < K) (kw : K ≤ W) (hy : 0 < Y) (hA : A < M) (hB : B < M)
    (rough : ∀ p : ℕ, p.Prime → K < p → ¬p ∣ M)
    (divs : ∀ p : ℕ, p.Prime → p ≤ W → p ^ 2 ∣ Y)
    (roots : ∀ p : ℕ, p.Prime → K < p → ∃ S : Finset (ZMod (p ^ 2)), S.card ≤ 3 ∧ Slopes a b c d p S)
    (margin : 4 * (Y ^ 2 / K) + (3 * P + 4 * (8 * (M * Y) ^ 2 / W)) < Y ^ 2) :
    ∃ ij ∈ grid Y, ∀ p : ℕ, p.Prime → K < p → p ≤ P → ij ∉ badAt a b c d M A B Y p := by
  classical
  let event (p : ℕ) := if p.Prime then badAt a b c d M A B Y p else ∅
  have low (k : ℕ) (h : k ∈ Ico K W) :
      (event (k + 1)).card ≤ 4 * (Y ^ 2 / (k + 1) ^ 2) := by
    by_cases hp : (k + 1).Prime
    · obtain ⟨k₁, k₂⟩ := mem_Ico.mp h
      have pk : K < k + 1 := by omega
      obtain ⟨S, hs, spec⟩ := roots _ hp pk
      simpa only [event, if_pos hp] using small (A := A) (B := B) hp (divs _ hp k₂)
        (rough _ hp pk) hs spec
    · simp [event, hp]
  have high (k : ℕ) (h : k ∈ Ico W P) :
      (event (k + 1)).card ≤ 3 + 4 * (8 * (M * Y) ^ 2 / (k + 1) ^ 2) := by
    by_cases hp : (k + 1).Prime
    · have wk := (mem_Ico.mp h).1
      obtain ⟨S, hs, spec⟩ := roots _ hp (by omega)
      simpa only [event, if_pos hp] using large hp hA hB hy hs spec
    · simp [event, hp]
  obtain ⟨ij, hg, avoid⟩ := uncovered hk (hk.trans_le kw) event low high margin
  exact ⟨ij, hg, fun p hp pk pp => by simpa only [event, if_pos hp] using avoid p pk pp⟩

theorem good_beyond_cutoff {a b c d : ℤ} {K M A B Y P : ℕ} (hy : 0 < Y)
    (hA : A < M) (hB : B < M) (ha : a ≠ 0) (irr : Irreducible (polynomial a b c d))
    (hP : 2 * (M * Y) ≤ P)
    (hP₂ : (a.natAbs + b.natAbs + c.natAbs + d.natAbs) * (2 * (M * Y)) ^ 3 ≤ P ^ 2)
    (ij : ℕ × ℕ) (hg : ij ∈ grid Y)
    (avoid : ∀ p : ℕ, p.Prime → K < p → p ≤ P → ij ∉ badAt a b c d M A B Y p)
    (primitive_small : ∀ p : ℕ, p.Prime → p ≤ K →
      ¬(p ∣ coord M A Y ij.1 ∧ p ∣ coord M B Y ij.2)) :
    let u := coord M A Y ij.1
    let v := coord M B Y ij.2
    u.Coprime v ∧ form a b c d u v ≠ 0 ∧
      ∀ p : ℕ, p.Prime → K < p → ¬p^2 ∣ (form a b c d u v).natAbs := by
  let u := coord M A Y ij.1
  let v := coord M B Y ij.2
  have hb := point_mem_box hA hB hg
  have ru : M * Y ≤ u ∧ u < 2 * (M * Y) := mem_Ico.mp (mem_product.mp hb).1
  have rv : M * Y ≤ v ∧ v < 2 * (M * Y) := mem_Ico.mp (mem_product.mp hb).2
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hA) hy
  have nz := value_ne_zero ha irr u v (hx.trans_le rv.1)
  have cop : u.Coprime v := by
    by_contra nh
    obtain ⟨p, hp, pu, pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp nh
    by_cases pk : p ≤ K
    · exact primitive_small p hp pk ⟨pu,pv⟩
    · have pp := (Nat.le_of_dvd (hx.trans_le ru.1) pu).trans (ru.2.le.trans hP)
      exact avoid p hp (Nat.lt_of_not_ge pk) pp (mem_badAt.mpr ⟨hg, Or.inl ⟨pu, pv⟩⟩)
  refine ⟨cop,nz,fun p hp pk dv => ?_⟩
  have di : (p : ℤ)^2 ∣ form a b c d u v := by exact_mod_cast Int.natCast_dvd.mpr dv
  have bound : p ≤ P := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <|
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv).trans ((value_natAbs_le a b c d ru.2.le rv.2.le).trans hP₂)
  exact avoid p hp pk bound (mem_badAt.mpr ⟨hg, Or.inr ⟨cop,di⟩⟩)

theorem good_at_pair {a b c d : ℤ} {K M A B Y P : ℕ} (hy : 0 < Y)
    (hA : A < M) (hB : B < M) (ha : a ≠ 0) (irr : Irreducible (polynomial a b c d))
    (hP : 2 * (M * Y) ≤ P)
    (hP₂ : (a.natAbs + b.natAbs + c.natAbs + d.natAbs) * (2 * (M * Y)) ^ 3 ≤ P ^ 2)
    (localUnit : ∀ p : ℕ, p.Prime → p ≤ K → ∀ i j : ℕ,
      ¬(p : ℤ) ∣ form a b c d (coord M A Y i) (coord M B Y j))
    (ij : ℕ × ℕ) (hg : ij ∈ grid Y)
    (avoid : ∀ p : ℕ, p.Prime → K < p → p ≤ P → ij ∉ badAt a b c d M A B Y p) :
    let u := coord M A Y ij.1
    let v := coord M B Y ij.2
    u.Coprime v ∧ form a b c d u v ≠ 0 ∧ Squarefree (form a b c d u v).natAbs ∧
      ∀ p : ℕ, p.Prime → p ≤ K → ¬(p : ℤ) ∣ form a b c d u v := by
  have unit (p : ℕ) (hp : p.Prime) (pk : p ≤ K) := localUnit p hp pk ij.1 ij.2
  obtain ⟨cop,nz,above⟩ := good_beyond_cutoff hy hA hB ha irr hP hP₂ ij hg avoid
    (fun p hp pk h => unit p hp pk (common_dvd h.1 h.2 a b c d))
  refine ⟨cop,nz,Nat.squarefree_iff_prime_squarefree.mpr ?_,unit⟩
  intro p hp hp2
  rw [← pow_two] at hp2
  by_cases pk : p ≤ K
  · exact unit p hp pk (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2))
  · exact above p hp (Nat.lt_of_not_ge pk) hp2

theorem exists_pair (a b c d : ℤ) (ha : a ≠ 0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (L : ℕ) :
    ∃ u v : ℕ, u.Coprime v ∧ form a b c d u v ≠ 0 ∧
      Squarefree (form a b c d u v).natAbs ∧
        ∀ p : ℕ, p.Prime → p ≤ L → ¬(p : ℤ) ∣ form a b c d u v := by
  obtain ⟨E, hE, slopes⟩ := SquarefreeCubicLocalRoots.good_slopes ha irr
  let K := max 16 (max L E.natAbs)
  have hk : 16 ≤ K := le_max_left _ _
  have kl : L ≤ K := (le_max_left ..).trans (le_max_right ..)
  have ke : E.natAbs ≤ K := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨A, B, hA, hB, endpoints⟩ := endpoint_grid a b c d hc K
  obtain ⟨W, Y, P, kw, hy, divs, hP, hP₂, margin⟩ :=
    sizes (a.natAbs + b.natAbs + c.natAbs + d.natAbs) K K.factorial hk (Nat.factorial_pos _)
  have roots (p : ℕ) (hp : p.Prime) (pk : K < p) :
      ∃ S : Finset (ZMod (p ^ 2)), S.card ≤ 3 ∧ Slopes a b c d p S := by
    let : Fact p.Prime := ⟨hp⟩
    have good : ¬(p : ℤ) ∣ E := fun e =>
      (not_le_of_gt pk) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hE) (Int.natCast_dvd.mp e)).trans ke)
    obtain ⟨S, hs, spec⟩ := slopes p good
    refine ⟨S, hs, fun u v cop dv => ?_⟩
    simpa only [Int.cast_natCast] using (spec u v (Nat.isCoprime_iff_coprime.mpr cop) dv).2
  have rough (p : ℕ) (hp : p.Prime) (pk : K < p) : ¬p ∣ K.factorial :=
    fun e => (not_le_of_gt pk) (hp.dvd_factorial.mp e)
  obtain ⟨ij, hg, avoid⟩ := select_grid (by omega : 0 < K) kw hy hA hB rough divs roots margin
  obtain ⟨cop, nz, sf, good⟩ := good_at_pair hy hA hB ha irr hP hP₂
    (fun p hp pk => endpoints p hp pk Y) ij hg avoid
  exact ⟨_, _, cop, nz, sf, fun p hp pl => good p hp (pl.trans kl)⟩

#print axioms exists_pair

end ThreeCubesResearch.SquarefreeCubicSieve
