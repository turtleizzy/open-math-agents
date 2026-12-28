import Dec27IDGridLift

/-! The modulus already contains a cube divisor before the two short corrections.
The final error has exactly the prescribed order at the moving prime. -/
namespace ThreeCubesResearch.CubeFactor.Grid

variable {p k : ℕ} {n C x d r : ℤ}

def modulus (d : ℤ) (p k : ℕ) : ℤ := d^3*((p:ℤ)^k)^5

structure Mark (n C x d r : ℤ) (p k : ℕ) : Prop where
  source : Large n x d r
  firstUnit : (d:ZMod p)=1
  lastUnit : (r:ZMod p)≠0
  positive : 0<k
  density : d^823 ≤ modulus d p k ^ 171 ∧ modulus d p k ^ 171 ≤ (p:ℤ)^855*d^823
  small : |x|^823 ≤ C * modulus d p k ^ 357
  translated : ∀ u v : ℤ, ∃ y z t : ℤ, d∣y ∧ d∣z ∧
    n=x^3+y^3+z^3+modulus d p k*t ∧ (t:ZMod p)≠0 ∧
    |y-u|^823 ≤ C * modulus d p k ^ 357 ∧ |z-v|^823 ≤ C * modulus d p k ^ 357

theorem fixed_prime (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hp : p.Prime) (hi : p%3=2) (hp₀ : 126<p) (hpn : n.natAbs<p) (H : ℕ) :
    ∃ x d r k, (H:ℤ)<d ∧ Mark n (bound n^823*(p:ℤ)^684) x d r p k := by
  obtain ⟨x,d,r,hd,hL,hf,hr⟩ := select hn ha hp hp₀ H
  have hr' : (r:ZMod p)≠0 := by rw [hr];exact small_nonzero hn hpn
  have hd0 : 0<d := by omega
  have hp1 : 1<(p:ℤ) := by omega
  obtain ⟨k,hk,hlo,hhi⟩ := balance hp1 hd0
  let P := (p:ℤ)^k
  have hP : 0<P := pow_pos (by omega : 0<(p:ℤ)) _
  have hB := bound_one hn
  have hw := width hd0 hP hhi
  have hb : ∀ a : ℤ, |a| ≤ bound n*(d*P^3) →
      |a|^823 ≤ bound n^823*(p:ℤ)^684 * modulus d p k ^357 := by
    intro a h
    calc
      _ ≤ (bound n*(d*P^3))^823 := pow_le_pow_left₀ (abs_nonneg _) h _
      _ = bound n^823 * (d*P^3)^823 := mul_pow ..
      _ ≤ bound n^823 * ((p:ℤ)^684 * (d^3*P^5)^357) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := (mul_assoc ..).symm
  refine ⟨x,d,r,k,hd,hL,hf,hr',hk,density hd0 hP hlo hhi,
    hb x (first_width hn hd0 hP hlo hL.size),?_⟩
  intro u v
  obtain ⟨a,b,t,he,ht,hu,hv⟩ := two hp hi hr' hd0 hk u v
  have hs : d*P^3 ≤ bound n*(d*P^3) := le_mul_of_one_le_left (by positivity) hB
  refine ⟨d*a,d*b,t,dvd_mul_right ..,dvd_mul_right ..,?_,ht,
    hb _ (hu.trans hs),hb _ (hv.trans hs)⟩
  rw [hL.identity,he]
  unfold modulus
  ring

/-- The same prime and constant work at all heights and all translated boxes. -/
theorem family_short (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (N : ℕ) :
    ∃ (p : ℕ) (C : ℤ), p.Prime ∧ p%3=2 ∧ N<p ∧ 0<C ∧
      ∀ H : ℕ, ∃ x d r k, (H:ℤ)<d ∧ Mark n C x d r p k := by
  obtain ⟨p,hp,hi,h,h₀,hpn⟩ := prime n N
  have hb := bound_one hn
  have hp1 := hp.pos
  exact ⟨p,_,hp,hi,h,by positivity,fixed_prime hn ha hp hi h₀ hpn⟩

theorem short (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ C : ℤ, 0<C ∧ ∀ H : ℕ, ∃ M x : ℤ, (H:ℤ)<M ∧ |x|^823≤C*M^357 ∧
      ∀ u v : ℤ, ∃ y z : ℤ,
        M ∣ n-x^3-y^3-z^3 ∧ |y-u|^823≤C*M^357 ∧ |z-v|^823≤C*M^357 := by
  obtain ⟨p,C,hp,_,_,hC,he⟩ := family_short hn ha 0
  refine ⟨C,hC,?_⟩
  intro H
  obtain ⟨x,d,r,k,hd,hm⟩ := he H
  refine ⟨modulus d p k,x,?_,hm.small,?_⟩
  · have hp1 : 1 ≤ (p:ℤ) := by exact_mod_cast hp.pos
    have hd₀ : 0 < d := by omega
    apply hd.trans_le
    unfold modulus
    exact (le_self_pow₀ (by omega : 1≤d) (by decide : 3≠0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ hp1)))
  intro u v
  obtain ⟨y,z,t,_,_,h,_,hy,hz⟩ := hm.translated u v
  exact ⟨y,z,⟨t,by linear_combination h⟩,hy,hz⟩

#print axioms fixed_prime
#print axioms family_short
#print axioms short

end ThreeCubesResearch.CubeFactor.Grid
