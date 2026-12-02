import SquarefreeCubicRectSizes
import SquarefreeCubicParameters
import SquarefreeCubicJointGrid

/-! Squarefree values of a finite family of irreducible binary cubics in a
fixed good residue class with the second parameter of square-root size. -/
namespace ThreeCubesResearch.SquarefreeCubicParabolicGrid

open Finset PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicSpacing
  SquarefreeCubicRectangles SquarefreeCubicParameters SquarefreeCubicCongruences SquarefreeCubicJointGrid
open SquarefreeCubicSieveBounds (Slopes)

private theorem select_many {k K M A B W U V P : ℕ} (a b c d : Fin k → ℤ)
    (hk : 0 < K) (kw : K ≤ W) (hu : 0 < U) (hv : 0 < V) (hA : A < M) (hB : B < M)
    (rough : ∀ p : ℕ, p.Prime → K < p → ¬p ∣ M)
    (divs : ∀ p : ℕ, p.Prime → p ≤ W → p^2 ∣ U ∧ p^2 ∣ V)
    (roots : ∀ i (p : ℕ), p.Prime → K < p →
      ∃ S : Finset (ZMod (p^2)), S.card ≤ 3 ∧ Slopes (a i) (b i) (c i) (d i) p S)
    (margin : (4*k)*((U*V)/K)+((3*k)*P.primeCounting+(4*k)*(8*(M*U)*(M*V)/W)) < (U*V)) :
    ∃ ij ∈ rectGrid U V, ∀ i (p : ℕ), p.Prime → K<p → p≤P →
      ij ∉ badAt (a i) (b i) (c i) (d i) M A B U V p := by
  classical
  let bad (p : ℕ) (i : Fin k) := badAt (a i) (b i) (c i) (d i) M A B U V p
  let event (p : ℕ) := if p.Prime then univ.biUnion (bad p) else ∅
  have low (j : ℕ) (hj : j ∈ Ico K W) : (event (j+1)).card ≤ 4*k*((U*V)/(j+1)^2) := by
    by_cases hp : (j+1).Prime
    · obtain ⟨jl,jr⟩ := mem_Ico.mp hj
      have pk : K < j+1 := by omega
      calc _ ≤ (univ : Finset (Fin k)).card*(4*((U*V)/(j+1)^2)) := by
              simp only [event,if_pos hp]
              apply Finset.card_biUnion_le_card_mul
              intro i _
              obtain ⟨S,hs,rs⟩ := roots i _ hp pk
              exact small hp (divs _ hp jr).1 (divs _ hp jr).2 (rough _ hp pk) hs rs
           _ = _ := by simp; ring
    · simp [event,hp]
  have high (j : ℕ) (hj : j ∈ Ico W P) :
      (event (j+1)).card ≤ (if (j+1).Prime then 3*k else 0)+4*k*(8*(M*U)*(M*V)/(j+1)^2) := by
    by_cases hp : (j+1).Prime
    · rw [if_pos hp]
      have wj := (mem_Ico.mp hj).1
      calc _ ≤ (univ : Finset (Fin k)).card*(3+4*(8*(M*U)*(M*V)/(j+1)^2)) := by
              simp only [event,if_pos hp]
              apply Finset.card_biUnion_le_card_mul
              intro i _
              obtain ⟨S,hs,rs⟩ := roots i _ hp (by omega)
              exact large hp hA hB hu hv hs rs
           _ = _ := by simp; ring
    · simp [event,hp]
  obtain ⟨ij,hg,avoid⟩ := RectangularPrimeSieve.select hk (hk.trans_le kw) event low high margin
  refine ⟨ij,hg,fun i p hp pk pP h => avoid p pk pP ?_⟩
  simp only [event,if_pos hp,mem_biUnion]
  exact ⟨i,mem_univ _,h⟩

theorem good_beyond_cutoff {a b c d : ℤ} {K M A B U V P : ℕ} (hu : 0 < U) (hv : 0 < V) (vu : V≤U)
    (hA : A < M) (hB : B < M) (ha : a ≠ 0) (irr : Irreducible (polynomial a b c d))
    (hP : 2 * (M * U) ≤ P)
    (hP₂ : (a.natAbs + b.natAbs + c.natAbs + d.natAbs) * (2 * (M * U)) ^ 3 ≤ P ^ 2)
    (ij : ℕ × ℕ) (hg : ij ∈ rectGrid U V)
    (avoid : ∀ p : ℕ, p.Prime → K < p → p ≤ P → ij ∉ badAt a b c d M A B U V p)
    (primitive_small : ∀ p : ℕ, p.Prime → p ≤ K →
      ¬(p ∣ coord M A U ij.1 ∧ p ∣ coord M B V ij.2)) :
    let u := coord M A U ij.1
    let v := coord M B V ij.2
    u.Coprime v ∧ form a b c d u v ≠ 0 ∧
      ∀ p : ℕ, p.Prime → K < p → ¬p^2 ∣ (form a b c d u v).natAbs := by
  let u := coord M A U ij.1
  let v := coord M B V ij.2
  have hb := rect_mem_box hA hB hg
  have ru : M * U ≤ u ∧ u < 2 * (M * U) := mem_Ico.mp (mem_product.mp hb).1
  have rv : M * V ≤ v ∧ v < 2 * (M * V) := mem_Ico.mp (mem_product.mp hb).2
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hA) hu
  have hy := Nat.mul_pos (Nat.zero_lt_of_lt hA) hv
  have sidele := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M vu)
  have nz := value_ne_zero ha irr u v (hy.trans_le rv.1)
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
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv).trans ((value_natAbs_le a b c d ru.2.le (rv.2.le.trans sidele)).trans hP₂)
  exact avoid p hp pk bound (mem_badAt.mpr ⟨hg, Or.inr ⟨cop,di⟩⟩)

theorem simultaneous {k : ℕ} (hk : 0<k) (a b c d : Fin k → ℤ)
    (lead : ∀ i, a i≠0) (irr : ∀ i, Irreducible (polynomial (a i) (b i) (c i) (d i)))
    (loc : ∀ p : ℕ, p.Prime → ∃ u v : ℕ, ∀ i, ¬(p:ℤ)∣form (a i) (b i) (c i) (d i) u v)
    (L : ℕ) :
    ∃ u v : ℕ, L<v ∧ v^2≤4*u ∧ u<2*v^2 ∧ u.Coprime v ∧
      ∀ i, let F := form (a i) (b i) (c i) (d i) u v
           F≠0 ∧ Squarefree F.natAbs ∧ ∀p : ℕ, p.Prime → p≤L → ¬(p:ℤ)∣F := by
  classical
  choose E hE slopes using fun i => SquarefreeCubicLocalRoots.good_slopes (lead i) (irr i)
  let K := max (16*k) (max L (univ.sup fun i => (E i).natAbs))
  have kK : 16*k≤K := le_max_left ..
  have lk : L≤K := (le_max_left ..).trans (le_max_right ..)
  have kp : 0<K := by omega
  have eK (i : Fin k) : (E i).natAbs ≤ K :=
    (Finset.le_sup (f := fun i => (E i).natAbs) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..))
  have ex (p : ℕ) : ∃ u v : ℕ, p.Prime → ∀ i, ¬(p:ℤ)∣form (a i) (b i) (c i) (d i) u v := by
    by_cases hp : p.Prime
    · obtain ⟨x,y,h⟩ := loc p hp
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨0,0,fun h => (hp h).elim⟩
  choose f g spec using ex
  obtain ⟨M,A,B,hm,_,hA,hB,_,_,_,rough,classes⟩ :=
    grid_classes (N:=1) (by decide) 0 0 K kp f g
  let weight (i : Fin k) := (a i).natAbs+(b i).natAbs+(c i).natAbs+(d i).natAbs
  obtain ⟨W,U,V,P,kw,lv,hu,shape,divs,hP,hP₂,margin⟩ :=
    SquarefreeCubicRectSizes.sizes kK hm (univ.sup weight) L
  have hv : 0<V := by omega
  have vu : V≤U := by
    apply (Nat.mul_le_mul_left_iff hm).mp
    rw [shape]
    exact Nat.le_self_pow (by decide) _
  have roots (i : Fin k) (p : ℕ) (hp : p.Prime) (pk : K<p) :
      ∃ S : Finset (ZMod (p^2)), S.card ≤ 3 ∧ Slopes (a i) (b i) (c i) (d i) p S := by
    let : Fact p.Prime := ⟨hp⟩
    have good : ¬(p : ℤ) ∣ E i := fun h => (not_le_of_gt pk)
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr (hE i)) (Int.natCast_dvd.mp h)).trans (eK i))
    obtain ⟨S,hs,rs⟩ := slopes i p good
    exact ⟨S,hs,fun u v co dv => by
      simpa only [Int.cast_natCast] using (rs u v (Nat.isCoprime_iff_coprime.mpr co) dv).2⟩
  obtain ⟨ij,hg,avoid⟩ := select_many a b c d kp kw hu hv hA hB rough divs roots margin
  let x := coord M A U ij.1
  let y := coord M B V ij.2
  have unit (i : Fin k) (p : ℕ) (hp : p.Prime) (pk : p≤K) : ¬(p:ℤ)∣form (a i) (b i) (c i) (d i) x y := by
    intro bad
    have pn : ¬p∣1 := hp.not_dvd_one
    have cu := ((classes p hp pk U ij.1 0).2 pn).1
    have cv := ((classes p hp pk V 0 ij.2).2 pn).2
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr bad
    have atuv := (form_congr (a:=a i) (b:=b i) (c:=c i) (d:=d i) cu cv).symm.trans zero
    exact spec p hp i ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp atuv)
  have cp (p : ℕ) (hp : p.Prime) (pk : p≤K) : ¬(p∣x ∧ p∣y) :=
    fun h => unit ⟨0,hk⟩ p hp pk (common_dvd h.1 h.2 ..)
  have each (i : Fin k) := good_beyond_cutoff hu hv vu hA hB (lead i) (irr i) hP
    ((Nat.mul_le_mul_right _ (Finset.le_sup (f:=weight) (mem_univ i))).trans hP₂) ij hg (avoid i) cp
  obtain ⟨xl,xu⟩ : M*U≤x ∧ x<2*(M*U) := mem_Ico.mp (mem_product.mp (rect_mem_box hA hB hg)).1
  obtain ⟨yl,yu⟩ : M*V≤y ∧ y<2*(M*V) := mem_Ico.mp (mem_product.mp (rect_mem_box hA hB hg)).2
  refine ⟨x,y,lv.trans_le ((Nat.le_mul_of_pos_left _ hm).trans yl),?_,?_,(each ⟨0,hk⟩).1,?_⟩
  · calc
      y^2 ≤ (2*(M*V))^2 := Nat.pow_le_pow_left yu.le _
      _ = 4*(M*U) := by rw [shape];ring
      _ ≤ 4*x := Nat.mul_le_mul_left _ xl
  · rw [shape] at xu
    exact xu.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left yl 2))
  · intro i
    refine ⟨(each i).2.1,Nat.squarefree_iff_prime_squarefree.mpr ?_,fun p hp pl => unit i p hp (pl.trans lk)⟩
    intro p hp dv
    rw [←pow_two] at dv
    by_cases pk : p≤K
    · exact unit i p hp pk (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2≠0)).trans dv))
    · exact (each i).2.2 p hp (by omega) dv

#print axioms simultaneous
end ThreeCubesResearch.SquarefreeCubicParabolicGrid
