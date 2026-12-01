import EnergySieveData
import EnergyTriples

namespace A399669.Energy
open Finset MathlibNt.SieveTheory.LiuWeight

private theorem large_prime_coprime {p Y : ℕ} (hp : p.Prime) (hY : Y<p) :
    (primorial Y).Coprime p := by
  apply (hp.coprime_iff_not_dvd.2 ?_).symm
  intro hd
  have h := Nat.mem_primeFactors.2 ⟨hp,hd,primorial_ne_zero Y⟩
  rw [primeFactors_primorial] at h
  exact hY.not_ge (Nat.mem_primesLE.1 h).1

theorem primeTriples_le_sifted (N Y : ℕ) :
    ((primeTriples N).card:ℝ) ≤ (sieve N (primorial Y) (squarefree_primorial Y)).siftedSum+
       4*((Y:ℝ)+1)*(N:ℝ)^2 := by
  let P := primorial Y
  let K := (box N).filter fun t => P.Coprime (code N P t)
  let I := range N
  let J := range (Y+1)
  let A := J ×ˢ (I ×ˢ I)
  let B := I ×ˢ (J ×ˢ I)
  let C := I ×ˢ (I ×ˢ J)
  let D := (primeTriples N).filter fun t => t.1+t.2.1-t.2.2≤Y
  have hs : primeTriples N ⊆ (((K∪A)∪B)∪C)∪D := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hbox,hx,hy,hz,hxyz,hq⟩ := mem_filter.1 h
    obtain ⟨xN,yN,zN⟩ := mem_box.1 hbox
    change x<N at xN
    change y<N at yN
    change z<N at zN
    simp only [mem_union]
    by_cases ha : x≤Y
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 (by omega),
        mem_product.2 ⟨mem_range.2 yN,mem_range.2 zN⟩⟩))))
    by_cases hb : y≤Y
    · exact Or.inl (Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 xN,mem_product.2
        ⟨mem_range.2 (Nat.lt_succ_of_le hb),mem_range.2 zN⟩⟩)))
    by_cases hc : z≤Y
    · exact Or.inl (Or.inr (mem_product.2 ⟨mem_range.2 xN,mem_product.2 ⟨mem_range.2 yN,
        mem_range.2 (Nat.lt_succ_of_le hc)⟩⟩))
    by_cases hd : x+y-z≤Y
    · exact Or.inr (mem_filter.2 ⟨h,hd⟩)
    have he : x+y+(N+1)*P-z=(x+y-z)+(N+1)*P := by omega
    have h4 : P.Coprime (x+y+(N+1)*P-z) := by
      rw [he,Nat.coprime_add_mul_right_right]
      exact large_prime_coprime hq (by omega)
    have hprod := ((large_prime_coprime hx (lt_of_not_ge ha)).mul_right
      (large_prime_coprime hy (lt_of_not_ge hb))).mul_right (large_prime_coprime hz (lt_of_not_ge hc))
    exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.2 ⟨hbox,hprod.mul_right h4⟩))))
  have hb : D.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun t => (t.1+t.2.1-t.2.2,t.1,t.2.1))
    · intro t ht
      obtain ⟨hpp,hsmall⟩ := mem_filter.1 ht
      obtain ⟨hx,hy,hz⟩ := mem_box.1 (mem_filter.1 hpp).1
      exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hsmall),mem_product.2 ⟨mem_range.2 hx,mem_range.2 hy⟩⟩
    · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' he
      change (x+y-z,x,y)=(x'+y'-z',x',y') at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1,rfl,rfl⟩ := he
      have hh := (mem_filter.1 (mem_filter.1 ht).1).2.2.2.2.1
      have hh' := (mem_filter.1 (mem_filter.1 ht').1).2.2.2.2.1
      change z≤x+y at hh
      change z'≤x+y at hh'
      have : z=z' := by omega
      subst z'
      rfl
  have h0 := Finset.card_le_card hs
  have h1 := card_union_le (((K∪A)∪B)∪C) D
  have h2 := card_union_le ((K∪A)∪B) C
  have h3 := card_union_le (K∪A) B
  have h4 := card_union_le K A
  have ha : A.card=(Y+1)*N^2 := by simp [A,I,J,pow_two]
  have he : B.card=A.card := by simp [B,A,I,J];ring
  have hf : C.card=A.card := by simp [C,A,I,J];ring
  rw [sieve_sifted]
  change ((primeTriples N).card:ℝ) ≤ (K.card:ℝ)+_
  exact_mod_cast (show (primeTriples N).card ≤ K.card+4*(Y+1)*N^2 by
    have : (primeTriples N).card ≤ K.card+4*A.card := by omega
    simpa only [ha,Nat.mul_assoc] using this)

theorem primeTriples_selberg (N Y R : ℕ) (hR : 1≤R) :
    ((primeTriples N).card:ℝ) ≤ (N:ℝ)^3 /
      truncatedSelbergDenominator (sieve N (primorial Y) (squarefree_primorial Y)) R +
      ((R:ℝ)^2+1)^3*(3*R^2*(N:ℝ)^2)+4*(Y+1)*(N:ℝ)^2 := by
  let S := sieve N (primorial Y) (squarefree_primorial Y)
  have hrem (d : ℕ) (hd : d∈S.prodPrimes.divisors) (hle : d≤R^2) :
      |S.rem d| ≤ 3*(R:ℝ)^2*(N:ℝ)^2 := by
    apply (sieve_rem N (primorial Y) d (squarefree_primorial Y) (Nat.mem_divisors.1 hd).1).trans
    gcongr
    exact_mod_cast hle
  exact (primeTriples_le_sifted N Y).trans (add_le_add_left (sifted_le S R hR (by positivity) hrem) _)

end A399669.Energy
#print axioms A399669.Energy.primeTriples_selberg
