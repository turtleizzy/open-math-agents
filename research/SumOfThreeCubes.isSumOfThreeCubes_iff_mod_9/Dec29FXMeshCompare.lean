import Dec29FXMeshApprox

/-! Products of disjoint prime powers and height reduction by one scale. -/
namespace ThreeCubesResearch.MeshSharp
open Stride Finset

variable {T : ℕ → Vec} {S : Finset ℕ} {A V : Vec} {D E n C z : ℤ}
  {p q k t s M r w : ℕ} {X Y : QVec}

theorem forced (ps : PrimeSet S n M) (many : r ≤ S.card) (pos : 0 < t)
    (sites : ∀ p ∈ S, ∃ j : ℕ, t^w ≤ p^j ∧ (p:ℤ)^j ∣ z)
    (small : |z| < (t:ℤ)^(w*r)) : z = 0 := by
  classical
  choose! j large div using sites
  have good : (S : Set ℕ).Pairwise
      (Function.onFun IsCoprime (fun p => (p:ℤ)^(j p))) := by
    intro p hp q hq ne
    have cop := (((Nat.coprime_primes (ps p hp).1 (ps q hq).1).mpr ne).pow (j p) (j q)).isCoprime
    rw [Nat.cast_pow,Nat.cast_pow] at cop
    exact cop
  apply zero_of_small_dvd (prod_dvd_of_coprime (z := z) good div)
  apply small.trans_le
  rw [pow_mul]
  have t1 : 1 ≤ (t:ℤ) := by exact_mod_cast pos
  calc
    _ ≤ ((t:ℤ)^w)^S.card := pow_le_pow_right₀ (one_le_pow₀ t1) many
    _ = ∏ _p ∈ S, (t:ℤ)^w := (prod_const _).symm
    _ ≤ _ := prod_le_prod (fun _ _ => by positivity)
      (fun p hp => by exact_mod_cast large p hp)

theorem Approx.all_multiples (h : Approx T (ratio A D) p t)
    (hp : p.Prime) (f : Family n C T) (d : D ≠ 0) :
    ∃ j : ℕ, t^18 ≤ p^j ∧
      ∀ q : ℕ, 0 < q → p^j ∣ q → ∀ i, (p:ℤ)^j ∣ A i-D*T q i^2 := by
  obtain ⟨j,prec,raw⟩ := h.read hp d
  refine ⟨j,prec,?_⟩
  intro q qp div i
  have a := f.compat _ _ (pow_pos hp.pos j) qp div i
  rw [Nat.cast_pow] at a
  convert dvd_sub (raw i) (dvd_mul_of_dvd_right a (D*(T q i+T (p^j) i)))
    using 1 <;> try rfl
  ring

theorem compare_at (hp : p.Prime) (f : Family n C T) (d : D ≠ 0) (e : E ≠ 0)
    (a : Approx T (ratio A D) p s) (b : Approx T (ratio V E) p t)
    (lo : t ≤ s) (i : Fin 3) :
    ∃ j : ℕ, t^18 ≤ p^j ∧ (p:ℤ)^j ∣ A i*E-V i*D := by
  obtain ⟨k,pk,ak⟩ := a.all_multiples hp f d
  obtain ⟨l,pl,bl⟩ := b.all_multiples hp f e
  have pos := Nat.mul_pos (pow_pos hp.pos k) (pow_pos hp.pos l)
  have x := (pow_dvd_pow (p:ℤ) (min_le_left k l)).trans
    (ak _ pos (dvd_mul_right _ _) i)
  have y := (pow_dvd_pow (p:ℤ) (min_le_right k l)).trans
    (bl _ pos (dvd_mul_left _ _) i)
  refine ⟨min k l,?_,?_⟩
  · rcases le_total k l with z | z
    · rw [min_eq_left z]; exact (Nat.pow_le_pow_left lo _).trans pk
    · rw [min_eq_right z]; exact pl
  · convert dvd_sub (dvd_mul_of_dvd_right x E) (dvd_mul_of_dvd_right y D)
      using 1 <;> try rfl
    ring

theorem product_gap {u v : ℤ} (pos : 2 ≤ t)
    (a : |u| ≤ ((t+1:ℕ):ℤ)^2574) (b : |v| ≤ (t:ℤ)^2574) :
    |u * v| ≤ (t:ℤ)^7722 := by
  rw [abs_mul]
  have le : ((t+1:ℕ):ℤ) ≤ (t:ℤ)^2 := by
    have tt : (2:ℤ) ≤ t := by exact_mod_cast pos
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith
  have h := a.trans (pow_le_pow_left₀ (by positivity) le _)
  calc
    _ ≤ ((t:ℤ)^2)^2574 * (t:ℤ)^2574 := mul_le_mul h b (abs_nonneg _) (by positivity)
    _ = _ := by rw [←pow_mul,←pow_add]

theorem compare (f : Family n C T) (ps : PrimeSet S n M) (many : 450 ≤ S.card)
    (pos : 2 ≤ t) (lo : t ≤ s)
    (a : Low X (t+1)) (b : Low Y t)
    (u : Fits T X S s) (v : Fits T Y S t) :
    X = Y := by
  obtain ⟨D,A,d,bd,ba,rfl⟩ := a
  obtain ⟨E,V,e,be,bv,rfl⟩ := b
  apply (ratio_eq d e).mpr
  intro i
  apply sub_eq_zero.mp
  apply forced ps many (show 0 < t by omega)
    (fun p hp => compare_at (ps p hp).1 f d e (u p hp) (v p hp) lo i)
  have t2 : (2 : ℤ) ≤ t := by exact_mod_cast pos
  calc
    _ ≤ |A i*E| + |V i*D| := abs_sub _ _
    _ ≤ (t:ℤ)^7722 + (t:ℤ)^7722 :=
      add_le_add (product_gap pos (ba i) be)
        (mul_comm (V i) D ▸ product_gap pos bd (bv i))
    _ = 2*(t:ℤ)^7722 := (two_mul _).symm
    _ ≤ (t:ℤ) * t^7722 := mul_le_mul_of_nonneg_right t2 (by positivity)
    _ = (t:ℤ)^7723 := (pow_succ' _ _).symm
    _ < _ := pow_lt_pow_right₀ (by omega) (by decide)

#print axioms forced
#print axioms compare_at
#print axioms compare

end ThreeCubesResearch.MeshSharp
