import Dec27TransferTurn
import Dec27TransferNarrow
import Dec27TransferCofinal

/-! The same fixed cofactor permits arbitrary relative accuracy. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {b d T : ℤ} {P M : ℕ} {V A C : Eis}

theorem narrow_bound (ht : 1≤T) (hi : 0<V.im) (he : (8*T+1)*V.im≤V.re) :
    12*V.im^2*T^2≤V.norm := by
  rw [norm_formula]
  have h : 8*T*V.im≤V.re-V.im := by linarith
  have hp : 0≤8*T*V.im := by positivity
  have sq := pow_le_pow_left₀ hp h 2
  have hq := mul_nonneg (hp.trans h) hi.le
  linarith [sq_nonneg (T*V.im),sq_nonneg V.im]

theorem close_turn (ht : 1≤T) (hi : 0<V.im) (he : (8*T+1)*V.im≤V.re)
    (hr : 0<V.norm) (A : Eis) :
    let l := 2*V.norm.natAbs+1
    ∃ j : ℕ, j≤l ∧ T^2*ell (turn V A l j)^2≤(V^l*A).norm := by
  let K := 2*V.norm.natAbs
  have hu : 0<3*V.im^2 := by positivity
  have hk : 2*V.norm ≤ (K:ℤ)*(3*V.im^2) := by
    have e : (K:ℤ)=2*V.norm := by simp [K,Int.natAbs_of_nonneg hr.le]
    rw [e]
    nlinarith [mul_nonneg hr.le (show 0≤3*V.im^2-1 by omega)]
  obtain ⟨j,hj,htj⟩ := crossing hr hu hk (fun i => ell (turn V A (K+1) i))
    (fun i h => steps V A h) (fun i h => second_steps V A h)
  refine ⟨j,hj,?_⟩
  apply le_of_mul_le_mul_left _ (show 0<12*V.im^2 by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (narrow_bound ht hi he) (sq_nonneg _)).trans htj

theorem Cofinal.angle (h : Cofinal b P M d) (r : Range b P M) (ht : 1≤T) (L : ℤ) :
    ∃ Y : ℤ, L<Y ∧ ∃ W : Eis, Marked b P M Y d W ∧ T^2*ell W^2≤W.norm := by
  obtain ⟨V,hv,cv,hi,he⟩ := narrow r (show 1≤8*T+1 by omega)
  let l := 2*V.norm.natAbs+1
  obtain ⟨Y,hy,C,⟨A,rfl⟩,e⟩ := h (V^l) (by rw [map_pow];exact hv.pow l) L
  obtain ⟨j,hj,hh⟩ := close_turn ht hi he hv.pos A
  let W := turn V A l j
  have hn : W.norm=(V^l*A).norm := turn_norm V A hj
  have hm : Rel M W (V^l*A) := turn_rel cv A l j
  exact ⟨Y,hy,W,⟨e.input,e.cofactor,by rw [hn];exact e.factor,
    by rw [hn];exact e.eq,(hm.1.add hm.2).trans e.mark⟩,by rw [hn];exact hh⟩

theorem Marked.nonzero {Y : ℤ} (e : Marked b P M Y d C) (r : Range b P M) :
    ell C≠0 := by
  intro h
  have hm : ell C ≡ d [ZMOD M] := e.mark
  rw [h] at hm
  have dp := (r.primes Nat.prime_two).mpr (by have := r.seven;omega)
  exact e.cofactor.free 2 Nat.prime_two (by have := r.seven;omega)
    ((hm.of_dvd dp).dvd_iff.mp (dvd_zero _))

theorem approx (r : Range b P M) (h : Level b) :
    ∃ d : ℤ, Good b P d ∧ ∀ T L : ℤ, 1≤T →
      ∃ Y : ℤ, L<Y ∧ ∃ C : Eis, Marked b P M Y d C ∧ T^2*(ell C-d)^2≤C.norm := by
  obtain ⟨d,hd,hc⟩ := cofinal r h
  refine ⟨d,hd,?_⟩
  intro T L ht
  have hp := hd.pos
  obtain ⟨Y,hy,C,e,he⟩ := hc.angle r (T:=T*(d+1)) (by nlinarith) L
  refine ⟨Y,hy,C,e,?_⟩
  have ne := e.nonzero r
  have ha := Int.add_one_le_iff.mpr (abs_pos.mpr ne)
  have h1 : |ell C-d| ≤ |(d+1)*ell C| := by
    rw [abs_mul,abs_of_pos (show 0<d+1 by omega)]
    apply (abs_sub _ _).trans
    rw [abs_of_pos hp]
    nlinarith
  rw [mul_pow,mul_assoc,←mul_pow] at he
  exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr h1) (sq_nonneg T)).trans he

#print axioms approx

end ThreeCubesResearch.ResidualTransfer
