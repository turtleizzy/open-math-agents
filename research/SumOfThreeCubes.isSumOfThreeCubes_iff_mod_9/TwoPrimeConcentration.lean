import InertResidualDescent

/-! Cubic nonresiduosity of 2 ensures that the prime factors of 2p must
belong to the same part in the three-factor descent. -/

namespace ThreeCubesResearch.TwoPrimeConcentration
open InertResidualFactors InertResidualDescent

private theorem separate {p : ℕ} [Fact p.Prime] (nc : ∀ x : ZMod p, x^3≠2)
    {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
    (rel : A+B=C ∨ A+C=B ∨ B+C=A)
    (pa : (p:ℤ)∣A) (eb : (2:ℤ)∣B) (e : A*B*C=(2*(p:ℤ))*t^3) : False := by
  obtain ⟨a,ha⟩ := pa
  obtain ⟨b,hb⟩ := eb
  have eq : a*b*C=t^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) (show (p:ℤ)≠0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero))
    rw [ha,hb] at e; linear_combination e
  obtain ⟨v,w,c,hv,hw,hc,_⟩ := three_factors (k:=1) (by decide)
    ((ab.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩)).of_isCoprime_of_dvd_right
      (show b∣B from ⟨2,by rw [hb];ring⟩))
    (ac.of_isCoprime_of_dvd_left (show a∣A from ⟨p,by rw [ha];ring⟩))
    (bc.of_isCoprime_of_dvd_left (show b∣B from ⟨2,by rw [hb];ring⟩))
    (one_dvd C) (by simpa using eq)
  simp only [one_mul] at hc
  have A0 : (A:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨a,ha⟩
  have B1 : (B:ZMod p)=2*(w:ZMod p)^3 := by rw [hb,hw];push_cast; rfl
  have C1 : (C:ZMod p)=(c:ZMod p)^3 := by rw [hc];push_cast; rfl
  have wn : (w:ZMod p)≠0 := by
    intro z
    have B0 : (B:ZMod p)=0 := by simp [B1,z]
    have PP := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)
    exact PP.not_isUnit (ab.isUnit_of_dvd' ⟨a,ha⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 B0))
  have sign : (B:ZMod p)=(C:ZMod p) ∨ (B:ZMod p)= -(C:ZMod p) := by
    rcases rel with r|r|r
    · left; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; simpa [A0] using H
    · left; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; simpa [A0] using H.symm
    · right; have H := congrArg (fun v:ℤ=>(v:ZMod p)) r; push_cast at H; rw [A0] at H; exact eq_neg_of_add_eq_zero_left H
  rw [B1,C1] at sign
  rcases sign with r|r
  · apply nc ((c:ZMod p)/w); field_simp; linear_combination -r
  · apply nc (-(c:ZMod p)/w); field_simp; linear_combination -r

theorem concentrates {p : ℕ} (pp : p.Prime) (big : 2<p)
    (nc : ∀ x : ZMod p, x^3≠2) : Concentrates (2*(p:ℤ)) := by
  let : Fact p.Prime := ⟨pp⟩
  have pp' := Nat.prime_iff_prime_int.mp pp
  have cp : IsCoprime (p:ℤ) 2 := pp'.coprime_iff_not_dvd.2 (by
    intro d; have dv : p∣2 := by exact_mod_cast d
    have := Nat.le_of_dvd (by decide : 0<2) dv;omega)
  have single {A B C t : ℤ} (ab : IsCoprime A B) (ac : IsCoprime A C) (bc : IsCoprime B C)
      (rel : A+B=C ∨ A+C=B ∨ B+C=A) (e : A*B*C=(2*(p:ℤ))*t^3) (pa : (p:ℤ)∣A) :
      2*(p:ℤ)∣A := by
    have ed : (2:ℤ)∣A*B*C := ⟨(p:ℤ)*t^3,by linear_combination e⟩
    rcases Int.prime_two.dvd_mul.mp ed with d|d
    · rcases Int.prime_two.dvd_mul.mp d with d|d
      · exact cp.symm.mul_dvd d pa
      · exact (separate nc ab ac bc rel pa d e).elim
    · have flip : A+C=B ∨ A+B=C ∨ C+B=A := by
        rcases rel with h|h|h <;> omega
      exact (separate nc ac ab bc.symm flip pa d (show A*C*B=2*(p:ℤ)*t^3 by linear_combination e)).elim
  intro L M P t lm lp mp add prod
  have pd : (p:ℤ)∣L*M*P := ⟨2*t^3,by linear_combination prod⟩
  rcases pp'.dvd_mul.mp pd with d|d
  · rcases pp'.dvd_mul.mp d with d|d
    · exact Or.inl (single lm lp mp (Or.inl add) prod d)
    · exact Or.inr (Or.inl (single lm.symm mp lp (Or.inl (show M+L=P by omega))
        (show M*L*P=2*(p:ℤ)*t^3 by linear_combination prod) d))
  · exact Or.inr (Or.inr (single lp.symm mp.symm lm (Or.inr (Or.inr add))
      (show P*L*M=2*(p:ℤ)*t^3 by linear_combination prod) d))

end ThreeCubesResearch.TwoPrimeConcentration
