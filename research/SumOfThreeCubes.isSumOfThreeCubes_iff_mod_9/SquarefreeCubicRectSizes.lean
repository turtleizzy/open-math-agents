import RectangularPrimeSieve

/-! Compatible lattice scales for a squarefree sieve with one side equal to
the square of the other in the original parameter coordinates. -/
namespace ThreeCubesResearch.SquarefreeCubicRectSizes
open Filter

theorem sizes {k K M : ℕ} (hk : 16*k≤K) (hm : 0<M) (C L : ℕ) :
    ∃ W U V P : ℕ, K≤W ∧ L<V ∧ 0<U ∧ M*U=(M*V)^2 ∧
      (∀ p : ℕ, p.Prime → p≤W → p^2∣U ∧ p^2∣V) ∧
      2*(M*U)≤P ∧ C*(2*(M*U))^3≤P^2 ∧
      4*k*(U*V/K)+(3*k*P.primeCounting+4*k*(8*(M*U)*(M*V)/W))<U*V := by
  let W := K+128*k*M^2+1
  let H := C*(2*M^2)^3+2*M^2+1
  have hp : 0<H := by dsimp [H]; omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp (RectangularPrimeSieve.sparse_count (12*k*H))
  let T := W.factorial^2*(N+L+1)
  have fac : 0<W.factorial^2 := pow_pos (Nat.factorial_pos _) _
  have ft : N+L+1≤T := Nat.le_mul_of_pos_left _ fac
  have tp : 0<T := by omega
  let U := M*T^2
  let P := H*T^3
  have ut : 0<U := Nat.mul_pos hm (pow_pos tp _)
  have t₃ : T≤T^3 := Nat.le_self_pow (by decide) _
  have p₀ : T≤P := t₃.trans (Nat.le_mul_of_pos_left _ hp)
  have pi := hN P ((by omega : N≤T).trans p₀)
  have count : 12*k*P.primeCounting ≤ U*T := by
    apply (Nat.mul_le_mul_left_iff hp).mp
    have left : H*(12*k*P.primeCounting)=12*k*H*P.primeCounting := by ring
    rw [left]
    exact pi.trans <| Nat.mul_le_mul_left H <| calc
      T^3 ≤ M*T^3 := Nat.le_mul_of_pos_left _ hm
      _ = U*T := by dsimp [U];ring
  have low : 16*k*(U*T/K)≤U*T := (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have high : 16*k*(8*(M*U)*(M*T)/W)≤U*T := by
    apply (Nat.mul_le_mul_left_iff (show 0<8*M^2 by positivity)).mp
    calc
      _ = (128*k*M^2)*(8*(M*U)*(M*T)/W) := by ring
      _ ≤ W*(8*(M*U)*(M*T)/W) := Nat.mul_le_mul_right _ (by dsimp [W];omega)
      _ ≤ 8*(M*U)*(M*T) := Nat.mul_div_le _ _
      _ = _ := by ring
  refine ⟨W,U,T,P,by dsimp [W];omega,by omega,ut,by dsimp [U];ring,?_,?_,?_,?_⟩
  · intro p pp pw
    have dvd : p^2∣T := (pow_dvd_pow_of_dvd (pp.dvd_factorial.mpr pw) 2).trans (dvd_mul_right ..)
    exact ⟨dvd.trans ((dvd_pow_self T (by decide : 2≠0)).trans (dvd_mul_left ..)),dvd⟩
  · change 2*(M*(M*T^2))≤H*T^3
    calc
      _ = (2*M^2)*T^2 := by ring
      _ ≤ H*T^3 := Nat.mul_le_mul (by dsimp [H];omega) (Nat.pow_le_pow_right tp (by decide))
  · change C*(2*(M*(M*T^2)))^3≤(H*T^3)^2
    calc
      _ = (C*(2*M^2)^3)*(T^3)^2 := by ring
      _ ≤ H^2*(T^3)^2 := Nat.mul_le_mul_right _ ((show C*(2*M^2)^3≤H by dsimp [H];omega).trans
        (Nat.le_self_pow (by decide : 2≠0) _))
      _ = _ := by ring
  · have pos := Nat.mul_pos ut tp
    simp only [Nat.mul_assoc] at count low high ⊢
    omega

#print axioms sizes
end ThreeCubesResearch.SquarefreeCubicRectSizes
