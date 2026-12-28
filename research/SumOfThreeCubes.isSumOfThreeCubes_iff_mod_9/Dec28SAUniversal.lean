import Dec28SAOrders

/-! Every nonzero level admits arbitrarily large split primes with an exact local class theorem. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n : ℤ} {p : ℕ}

/-- The prime is chosen before the chart size, the order and all requested digits.
The chart and the starting residue are fixed before the precision and target. -/
theorem universal_classes (hn : n ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p%3=1 ∧ ∀ e : ℕ, 0<e → ∀ L : ℤ,
      ∃ k C D r : ℤ, ∃ U : Vec ℤ, ∃ P : Params n k C D U, L < k ∧
        ExactOrder (p:ℤ) e P.v ∧ IsCoprime (p:ℤ) r ∧
        (∀ j : ℤ, A n C D ∣ 3*(j*r) ↔ P.u₀*(p:ℤ)^e ∣ j) ∧
        ∀ m : ℕ, ∀ T : ℤ, ∃ x : ℤ, ∀ y : ℤ, ∃ Y d : ℤ, ∃ V : Eis,
          Row n C D (r+P.move 1 y) Y d 1 V U ∧
          (T ≡ d-ell V [ZMOD (p:ℤ)^m] ↔ x ≡ y [ZMOD (p:ℤ)^m]) := by
  obtain ⟨p,hp,s⟩ := source hn B
  refine ⟨p,hp,s.prime,s.split,?_⟩
  intro e he L
  obtain ⟨k,C,D,U,P,hL,hv,nv,r,Y,d,V,w,cp,hd⟩ := s.arrange he L
  refine ⟨k,C,D,r,U,P,hL,⟨hv,nv⟩,cp,hd,?_⟩
  intro m T
  have pv := dvd_trans (dvd_pow_self (p:ℤ) he.ne') hv
  simpa only [one_mul] using P.local_class w pv cp T m

theorem Source.order_row (s : Source n p) {e m : ℕ} (he : 0 < e) (hm : 0 < m) (L : ℤ) :
    ∃ k C D r Y d : ℤ, ∃ U : Vec ℤ, ∃ P : Params n k C D U, ∃ V : Eis, L < Y ∧
      Row n C D r Y d 1 V U ∧ IsCoprime (p:ℤ) r ∧ ExactOrder (p:ℤ) e P.v ∧
      ExactOrder (p:ℤ) e (Y^3-n) ∧ ExactOrder (p:ℤ) e V.norm ∧
      ExactOrder (p:ℤ) m (d-ell V) ∧ ExactOrder (p:ℤ) (e+m) (Y^3-V.re^3-V.im^3-n) := by
  obtain ⟨k,C,D,U,P,hL,hv,nv,r,Y,d,V,w,cp,_⟩ := s.arrange he (8*L)
  have pv := dvd_trans (dvd_pow_self (p:ℤ) he.ne') hv
  obtain ⟨x,Y',d',V',w',e'⟩ := P.powers w pv cp ((p:ℤ)^m) (m+1)
  have cr := cop_mod cp (P.move_mod pv r 1 x)
  have pp := Nat.prime_iff_prime_int.mp s.prime
  have hd := ExactOrder.of_residue pp e'
  obtain ⟨hy,hq,hs⟩ := P.orders w' pp ⟨hv,nv⟩ cr he hm hd
  rw [one_mul] at hd hq hs
  exact ⟨k,C,D,_,Y',d',U,P,V',by linarith only [hL,P.base_large w'],w',cr,⟨hv,nv⟩,hy,hq,hd,hs⟩

/-- Independent exact orders for the norm factor and the error.
The last order is finite, so these triples do not solve the original equation. -/
theorem universal_orders (hn : n ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p%3=1 ∧ ∀ e m : ℕ, 0<e → 0<m → ∀ L : ℤ,
      ∃ Y X Z d : ℤ, L < Y ∧ Y^3-n=d*(X^2-X*Z+Z^2) ∧
      ExactOrder (p:ℤ) e (Y^3-n) ∧ ExactOrder (p:ℤ) e (X^2-X*Z+Z^2) ∧
      ExactOrder (p:ℤ) m (d-X-Z) ∧ ExactOrder (p:ℤ) (e+m) (Y^3-X^3-Z^3-n) := by
  obtain ⟨p,hp,s⟩ := source hn B
  refine ⟨p,hp,s.prime,s.split,?_⟩
  intro e m he hm L
  obtain ⟨_,_,_,_,Y,d,_,_,V,hL,w,_,_,hy,hq,hd,hs⟩ := s.order_row he hm L
  have eq := w.eq
  rw [one_mul,norm_formula] at eq
  rw [norm_formula] at hq
  exact ⟨Y,V.re,V.im,d,hL,eq,hy,hq,by rw [sub_sub]; exact hd,hs⟩

#print axioms universal_classes
#print axioms Source.order_row
#print axioms universal_orders

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply
