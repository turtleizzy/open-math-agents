import Dec27CRWholeCofactor

/-! Exact cofactor precision after orientation, for every nonzero level. -/

namespace ThreeCubesResearch.CRSplit.Whole

variable {n : ℤ} {d J : ℕ}

def Eligible (n : ℤ) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p∣d → p%3=1 ∧ ¬(p:ℤ)∣n ∧ ∃ a : ℤ, (p:ℤ)∣a^3-n

theorem Eligible.sign (g : Eligible n d) {s : ℤ} (hs : s=1 ∨ s= -1) :
    Eligible (s*n) d := by
  rcases hs with rfl|rfl
  · rwa [one_mul]
  intro p hp pd
  obtain ⟨h,e,a,ha⟩ := g p hp pd
  exact ⟨h,by simpa using e,-a,by rw [show (-a)^3- -1*n= -(a^3-n) by ring];exact dvd_neg.mpr ha⟩

/-- Arbitrarily large oriented cube bases and cofactors, with all
unmarked primes restricted to split primes above a prescribed bound. -/
theorem cofactor (ne : n≠0) (hd : 0<d) (hJ : 0<J)
    (cover : d∣J) (supp : ∀ p : ℕ, p.Prime → p∣J → p∣d) (good : Eligible n d)
    {u : ℤ} (hu : IsCoprime (J:ℤ) u) (M : ℕ) (L : ℤ) :
    ∃ s W A : ℤ, (s=1 ∨ s= -1) ∧ L<s*W ∧ L<A ∧
      W%2=1-n%2 ∧ IsCoprime W n ∧ IsCoprime (d:ℤ) A ∧
      (n%9≠4 → n%9≠5 → (s*(W^3-n))%9=1 ∨ (s*(W^3-n))%9=7) ∧
      s*(W^3-n)=d*A ∧ A ≡ u [ZMOD J] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  obtain ⟨s,hs,hb,h₉⟩ := orient n
  obtain ⟨m,h,sc⟩ := scaling hb
  have ns : s*n≠0 := mul_ne_zero (by omega) ne
  let N := max (max M d) n.natAbs
  obtain ⟨x,A,hx,h₂,h₉',he,ha,hp⟩ := sc.cofactor ns hd hJ cover supp
    (good.sign hs) hu N ((d:ℤ)*(|L|+1)+|n|)
  have e : s*((s*x)^3-n)=x^3-s*n := by rcases hs with rfl|rfl <;> ring
  have gx : |L|+1<x := by
    nlinarith [mul_nonneg (show 0≤(d:ℤ)-1 by omega) (show 0≤|L|+1 by positivity),abs_nonneg n]
  have hx' : 1<x := by linarith [abs_nonneg L]
  have cp : IsCoprime (s*x) n := by
    apply coprime_of_prime
    intro p pp dx dn
    have d0 : (p:ℤ) ∣ (s*x)^3-n := dvd_sub (dvd_pow dx (by decide)) dn
    have d1 := dvd_mul_of_dvd_right d0 s
    rw [e,he] at d1
    rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd d1 with pd|pa
    · exact (good p pp (by exact_mod_cast pd)).2.1 dn
    · have hl : n.natAbs<p := lt_of_le_of_lt (le_max_right _ _) (hp p pp pa).1
      have dy : p∣n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dn
      exact (not_lt_of_ge (Nat.le_of_dvd (by omega) dy)) hl
  have ca : IsCoprime (d:ℤ) A := by
    apply coprime_of_prime
    intro p pp pd pa
    have hl : d≤N := (le_max_right M d).trans (le_max_left _ _)
    exact (not_lt_of_ge ((Nat.le_of_dvd hd (by exact_mod_cast pd : p∣d)).trans hl)) (hp p pp pa).1
  refine ⟨s,s*x,A,hs,?_,?_,?_,cp,ca,?_,e.trans he,ha,?_⟩
  · rw [←mul_assoc,show s*s=1 by rcases hs with rfl|rfl <;> decide,one_mul]
    linarith [le_abs_self L]
  · have h₁ : s*n≤|n| := by rcases hs with rfl|rfl <;> simp [le_abs_self,neg_le_abs]
    have hg : x≤x^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (show 0≤x*(x+1) by positivity)]
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg d)
    nlinarith [mul_nonneg (Int.natCast_nonneg d) (sub_nonneg.mpr (le_abs_self L))]
  · rcases hs with rfl|rfl <;> norm_num at h₂ ⊢ <;> omega
  · intro h₄ h₅
    rw [e]
    exact h₉' (h₉ h₄ h₅)
  · intro p pp pa
    have hl : M≤N := (le_max_left M d).trans (le_max_left _ _)
    exact ⟨lt_of_le_of_lt hl (hp p pp pa).1,(hp p pp pa).2⟩

theorem with_multiplier (ne : n≠0) (hd : 0<d) (good : Eligible n d) (M : ℕ) :
    ∃ W A : ℤ, W^3-n=d*A ∧ ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  obtain ⟨s,W,A,hs,_,_,_,_,_,_,e,_,h⟩ := cofactor ne hd hd dvd_rfl (fun _ _ i => i)
    good (u:=1) ⟨0,1,by ring⟩ M 0
  rcases hs with rfl|rfl
  · exact ⟨W,A,by simpa using e,h⟩
  · exact ⟨W,-A,by linear_combination -e,fun p hp pa => h p hp (dvd_neg.mp pa)⟩

#print axioms cofactor
#print axioms with_multiplier

end ThreeCubesResearch.CRSplit.Whole
