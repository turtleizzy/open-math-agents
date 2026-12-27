import Dec27TransferFuture
import Dec27TransferApproximation

/-! Simultaneous approximation for signed levels by one primitive norm. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

theorem axis_bound {C : Eis} {T H : ℤ} (u v : ℤ)
    (h : T^2*ell (C*(⟨2*u+v,u-v⟩:Eis))^2≤H*(⟨2*u+v,u-v⟩:Eis).norm) :
    3*T^2*(u*C.re+v*C.im)^2 ≤ H*(u^2+u*v+v^2) := by
  rw [norm_formula] at h
  simp only [ell,re_mul,im_mul] at h
  linarith only [h]

/-- The cofactor is fixed before choosing divisors. A single residual then
works for all directions and all unit sum classes at the new divisor. -/
theorem simultaneous_sums {n : ℤ} (ne : n≠0)
    (hn : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ P M : ℕ, 0<M →
      ∃ (d : ℤ) (R : ℕ), 0<d ∧ P≤R ∧ ∀ m : ℕ, Good (s*n) R m →
        ∀ (k : ℕ) (T L : ℤ), 1≤T → ∃ Y H : ℤ, L<Y ∧ Y^3-s*n=d*H ∧ (m:ℤ)∣H ∧
          IsCoprime d H ∧ (∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-s*n → P<p ∧ p%3=1) ∧
          ∀ t : ℤ, IsCoprime (m:ℤ) t → ∀ u v : ℤ, ∃ X Z : ℤ,
            X^2-X*Z+Z^2=H ∧ IsCoprime X Z ∧ X+Z ≡ d [ZMOD M] ∧
            X+Z ≡ t [ZMOD (m:ℤ)^(k+1)] ∧ 3*T^2*(u*X+v*Z)^2 ≤ H*(u^2+u*v+v^2) := by
  obtain ⟨s,hs,h⟩ := orient hn
  refine ⟨s,hs,?_⟩
  intro P M hm
  obtain ⟨P',M',le,dv,r⟩ := enlarge (mul_ne_zero (show s≠0 by omega) ne) P M hm
  obtain ⟨d,R,Q,dp,pq,qr,w⟩ := all_spectra r h
  refine ⟨d,R,dp,le.trans (pq.trans qr),?_⟩
  intro m g k T L ht
  obtain ⟨Y,H,hy,dh,A,f⟩ := w m g k T L ht
  obtain ⟨C,c,nc,_⟩ := f 1 ⟨0,1,by ring⟩ 1
  refine ⟨Y,H,hy,by rw [←nc];exact c.eq,dh,by rw [←nc];exact c.coprime,?_,?_⟩
  · intro p pp pd
    obtain ⟨gt,sp,_⟩ := c.input.residual.prime p pp pd
    exact ⟨(le.trans pq).trans_lt gt,sp⟩
  intro t ct u v
  obtain ⟨B,cb,nb,_,e,z⟩ := f t ct ⟨2*u+v,u-v⟩
  exact ⟨B.re,B.im,by rw [←norm_formula];exact nb,cb.primitive.coords,
    cb.mark.of_dvd (by exact_mod_cast dv),e,axis_bound u v z⟩

#print axioms simultaneous_sums

end ThreeCubesResearch.ResidualTransfer
