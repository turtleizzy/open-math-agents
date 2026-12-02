import SquarefreeCubicJointGrid
import SquarefreeCubicSieve

/-! # Simultaneous squarefree values of a finite family of binary cubics

The square divisors of each individual cubic have primes of size at most
O(X^(3/2)) in a box of side X, independently of the number of forms.
This permits a finite union of the individual sieve bounds.
-/
namespace ThreeCubesResearch.SimultaneousSquarefreeCubics

open Finset PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicSpacing
  SquarefreeCubicSieveBounds SquarefreeCubicParameters SquarefreeCubicCongruences SquarefreeCubicSieve

private theorem select_many {k K M A B W Y P : ℕ} (a b c d : Fin k → ℤ)
    (hk : 0 < K) (kw : K ≤ W) (hy : 0 < Y) (hA : A < M) (hB : B < M)
    (rough : ∀ p : ℕ, p.Prime → K < p → ¬p ∣ M)
    (divs : ∀ p : ℕ, p.Prime → p ≤ W → p^2 ∣ Y)
    (roots : ∀ i (p : ℕ), p.Prime → K < p →
      ∃ S : Finset (ZMod (p^2)), S.card ≤ 3 ∧ Slopes (a i) (b i) (c i) (d i) p S)
    (margin : (4*k)*(Y^2/K)+((3*k)*P+(4*k)*(8*(M*Y)^2/W)) < Y^2) :
    ∃ ij ∈ grid Y, ∀ i (p : ℕ), p.Prime → K<p → p≤P →
      ij ∉ badAt (a i) (b i) (c i) (d i) M A B Y p := by
  classical
  let bad (p : ℕ) (i : Fin k) := badAt (a i) (b i) (c i) (d i) M A B Y p
  let event (p : ℕ) := if p.Prime then univ.biUnion (bad p) else ∅
  have low (j : ℕ) (hj : j ∈ Ico K W) : (event (j+1)).card ≤ 4*k*(Y^2/(j+1)^2) := by
    by_cases hp : (j+1).Prime
    · obtain ⟨jl,jr⟩ := mem_Ico.mp hj
      have pk : K < j+1 := by omega
      calc _ ≤ (univ : Finset (Fin k)).card*(4*(Y^2/(j+1)^2)) := by
              simp only [event,if_pos hp]
              apply Finset.card_biUnion_le_card_mul
              intro i _
              obtain ⟨S,hs,rs⟩ := roots i _ hp pk
              exact small hp (divs _ hp jr) (rough _ hp pk) hs rs
           _ = _ := by simp; ring
    · simp [event,hp]
  have high (j : ℕ) (hj : j ∈ Ico W P) :
      (event (j+1)).card ≤ 3*k+4*k*(8*(M*Y)^2/(j+1)^2) := by
    by_cases hp : (j+1).Prime
    · have wj := (mem_Ico.mp hj).1
      calc _ ≤ (univ : Finset (Fin k)).card*(3+4*(8*(M*Y)^2/(j+1)^2)) := by
              simp only [event,if_pos hp]
              apply Finset.card_biUnion_le_card_mul
              intro i _
              obtain ⟨S,hs,rs⟩ := roots i _ hp (by omega)
              exact large hp hA hB hy hs rs
           _ = _ := by simp; ring
    · simp [event,hp]
  obtain ⟨ij,hg,avoid⟩ := uncovered hk (hk.trans_le kw) event low high margin
  refine ⟨ij,hg,fun i p hp pk pP h => avoid p pk pP ?_⟩
  simp only [event,if_pos hp,mem_biUnion]
  exact ⟨i,mem_univ _,h⟩

/-- Primes in the lattice modulus retain any prescribed primitive residue.
Away from those primes all the cubics can be made squarefree simultaneously. -/
theorem outside_modulus {k : ℕ} (hk : 0 < k) (a b c d : Fin k → ℤ)
    (lead : ∀ i, a i ≠ 0) (irr : ∀ i, Irreducible (polynomial (a i) (b i) (c i) (d i)))
    {N : ℕ} (hN : 0 < N) (U V : ℕ)
    (primitive : ∀ p : ℕ, p.Prime → p ∣ N → ¬(p ∣ U ∧ p ∣ V))
    (loc : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ u v : ℕ, ∀ i, ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v)
    (L : ℕ) :
    ∃ u v : ℕ, L<u ∧ L<v ∧ u<2*v ∧ v<2*u ∧ u ≡ U [MOD N] ∧ v ≡ V [MOD N] ∧
      u.Coprime v ∧ ∀ i, form (a i) (b i) (c i) (d i) u v ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬p ∣ N → ¬p^2 ∣ (form (a i) (b i) (c i) (d i) u v).natAbs) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N → p≤L → ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
  classical
  choose E hE slopes using fun i => SquarefreeCubicLocalRoots.good_slopes (lead i) (irr i)
  let K := max (max (16*k) N) (max (L+1) (univ.sup fun i => (E i).natAbs))
  have kK : 16*k ≤ K := (le_max_left ..).trans (le_max_left ..)
  have nK : N ≤ K := (le_max_right ..).trans (le_max_left ..)
  have lk : L < K := (Nat.lt_succ_self _).trans_le ((le_max_left ..).trans (le_max_right ..))
  have eK (i : Fin k) : (E i).natAbs ≤ K :=
    (Finset.le_sup (f := fun i => (E i).natAbs) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..))
  have witnesses (p : ℕ) : ∃ u v : ℕ, p.Prime → ¬p ∣ N →
      ∀ i, ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
    by_cases h : p.Prime ∧ ¬p ∣ N
    · obtain ⟨u,v,ok⟩ := loc p h.1 h.2
      exact ⟨u,v,fun _ _ => ok⟩
    · exact ⟨0,0,fun pr pn => (h ⟨pr,pn⟩).elim⟩
  choose f g spec using witnesses
  obtain ⟨M,A,B,hm,km,hA,hB,nm,ar,br,rough,classes⟩ :=
    SquarefreeCubicJointGrid.grid_classes hN U V K nK f g
  let weight (i : Fin k) := (a i).natAbs+(b i).natAbs+(c i).natAbs+(d i).natAbs
  obtain ⟨W,Y,P,kw,hy,divs,hP,hP₂,margin⟩ := sizes_weighted k (univ.sup weight) K M kK hm
  have roots (i : Fin k) (p : ℕ) (hp : p.Prime) (pk : K<p) :
      ∃ S : Finset (ZMod (p^2)), S.card ≤ 3 ∧ Slopes (a i) (b i) (c i) (d i) p S := by
    let : Fact p.Prime := ⟨hp⟩
    have good : ¬(p : ℤ) ∣ E i := fun h => (not_le_of_gt pk)
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr (hE i)) (Int.natCast_dvd.mp h)).trans (eK i))
    obtain ⟨S,hs,rs⟩ := slopes i p good
    exact ⟨S,hs,fun u v co dv => by
      simpa only [Int.cast_natCast] using (rs u v (Nat.isCoprime_iff_coprime.mpr co) dv).2⟩
  obtain ⟨ij,hg,avoid⟩ := select_many a b c d (by omega) kw hy hA hB rough divs roots margin
  have localUnit (i : Fin k) (p : ℕ) (hp : p.Prime) (pk : p ≤ K) (pn : ¬p ∣ N) (l m : ℕ) :
      ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) (coord M A Y l) (coord M B Y m) := by
    intro dv
    obtain ⟨cu,cv⟩ := (classes p hp pk Y l m).2 pn
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
    have atuv := (form_congr (a := a i) (b := b i) (c := c i) (d := d i) cu cv).symm.trans zero
    exact spec p hp pn i ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp atuv)
  have cp (p : ℕ) (hp : p.Prime) (pk : p ≤ K) :
      ¬(p ∣ coord M A Y ij.1 ∧ p ∣ coord M B Y ij.2) := by
    rintro ⟨pu,pv⟩
    by_cases pn : p ∣ N
    · obtain ⟨cu,cv⟩ := (classes p hp pk Y ij.1 ij.2).1 pn
      exact primitive p hp pn ⟨(cu.dvd_iff (dvd_refl p)).mp pu,(cv.dvd_iff (dvd_refl p)).mp pv⟩
    · exact localUnit ⟨0,hk⟩ p hp pk pn ij.1 ij.2 (common_dvd pu pv ..)
  have each (i : Fin k) := good_beyond_cutoff hy hA hB (lead i) (irr i) hP
    ((Nat.mul_le_mul_right _ (Finset.le_sup (f := weight) (mem_univ i))).trans hP₂)
    ij hg (avoid i) cp
  obtain ⟨ur,us⟩ := mem_Ico.mp (mem_product.mp (point_mem_box hA hB hg)).1
  obtain ⟨vr,vs⟩ := mem_Ico.mp (mem_product.mp (point_mem_box hA hB hg)).2
  have mx := Nat.le_mul_of_pos_right M hy
  refine ⟨_,_,lk.trans_le (km.trans (mx.trans ur)),lk.trans_le (km.trans (mx.trans vr)),
    us.trans_le (Nat.mul_le_mul_left _ vr),vs.trans_le (Nat.mul_le_mul_left _ ur),
    ((coord_class M A Y ij.1).of_dvd nm).trans ar,((coord_class M B Y ij.2).of_dvd nm).trans br,
    (each ⟨0,hk⟩).1,fun i => ⟨(each i).2.1,fun p hp pn => ?_,
      fun p hp pn pl => localUnit i p hp (pl.trans lk.le) pn ij.1 ij.2⟩⟩
  by_cases pk : p ≤ K
  · exact fun dv => localUnit i p hp pk pn ij.1 ij.2 (Int.natCast_dvd.mpr
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv))
  · exact (each i).2.2 p hp (Nat.lt_of_not_ge pk)

private theorem unit_at_prime {N p : ℕ} {z : ℤ} (hp : p.Prime) (pn : p ∣ N)
    (unit : IsCoprime (N : ℤ) z) : ¬(p : ℤ) ∣ z := by
  intro bad
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).not_isUnit
    (unit.isUnit_of_dvd' (by exact_mod_cast pn) bad)

/-- All cubics have nonzero squarefree values at the same arbitrarily large
primitive pair in the prescribed parameter class. The local hypothesis says
that a common unit value is available away from the prescribed modulus. -/
theorem in_progression {k : ℕ} (hk : 0 < k) (a b c d : Fin k → ℤ)
    (lead : ∀ i, a i ≠ 0) (irr : ∀ i, Irreducible (polynomial (a i) (b i) (c i) (d i)))
    {N : ℕ} (hN : 0 < N) (U V : ℕ)
    (unit : ∀ i, IsCoprime (N : ℤ) (form (a i) (b i) (c i) (d i) U V))
    (loc : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ u v : ℕ, ∀ i, ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v)
    (L : ℕ) :
    ∃ u v : ℕ, L<u ∧ L<v ∧ u<2*v ∧ v<2*u ∧ u ≡ U [MOD N] ∧ v ≡ V [MOD N] ∧
      u.Coprime v ∧ ∀ i, form (a i) (b i) (c i) (d i) u v ≠ 0 ∧
        Squarefree (form (a i) (b i) (c i) (d i) u v).natAbs ∧
        ∀ p : ℕ, p.Prime → p≤L → ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
  have primitive (p : ℕ) (hp : p.Prime) (pn : p ∣ N) : ¬(p ∣ U ∧ p ∣ V) := fun h =>
    unit_at_prime hp pn (unit ⟨0,hk⟩) (common_dvd h.1 h.2 ..)
  obtain ⟨u,v,lu,lv,uv,vu,ru,rv,cp,all⟩ := outside_modulus hk a b c d lead irr hN U V primitive loc L
  refine ⟨u,v,lu,lv,uv,vu,ru,rv,cp,fun i => ?_⟩
  have inside (p : ℕ) (hp : p.Prime) (pn : p ∣ N) : ¬(p:ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
    intro dv
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
    have e := (form_congr (a := a i) (b := b i) (c := c i) (d := d i) (ru.of_dvd pn) (rv.of_dvd pn)).symm.trans zero
    exact unit_at_prime hp pn (unit i) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  refine ⟨(all i).1,Nat.squarefree_iff_prime_squarefree.mpr ?_,fun p hp pl => ?_⟩
  · intro p hp dp
    rw [← pow_two] at dp
    by_cases pn : p ∣ N
    · exact inside p hp pn (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dp))
    · exact (all i).2.1 p hp pn dp
  · by_cases pn : p ∣ N
    · exact inside p hp pn
    · exact (all i).2.2 p hp pn pl

#print axioms outside_modulus
#print axioms in_progression
end ThreeCubesResearch.SimultaneousSquarefreeCubics
