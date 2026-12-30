import Dec30IXCrossPell

/-! A Pell orbit in one coordinate, an exchange, then a Pell orbit in the other. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 1000000

def Seed (v : ℤ) : Prop :=
  0 < v ∧ ∃ m k : ℤ, W v m k = 0 ∧ 0 < m ∧ m % 2 = 1 ∧ 0 < k

private theorem travel (v m k A B a b : ℤ)
    (u : A^2-delta v*B^2=1) (ua : A=1+9*a) (ub : B=6*b) :
    W v (A*m+2*b*(9*k-4)) (k+a*(9*k-4)+2*delta v*b*m) = W v m k := by
  unfold W
  rw [show 9*(k+a*(9*k-4)+2*delta v*b*m)-4 =
    A*(9*k-4)+delta v*B*(3*m) by rw [ua, ub]; ring,
    show 3*(A*m+2*b*(9*k-4)) = A*(3*m)+B*(9*k-4) by rw [ub]; ring]
  linear_combination 19*((9*k-4)^2-delta v*(3*m)^2) * u

private theorem odd_of_unit (A B D b : ℤ) (u : A^2-D*B^2=1) (ub : B=6*b) :
    A%2=1 := by
  by_contra bad
  obtain ⟨q,r⟩ : ∃ q : ℤ, A=2*q := ⟨A/2, by omega⟩
  rw [r,ub] at u
  ring_nf at u
  omega

theorem grow {v : ℤ} (h : Seed v) (N : ℤ) (hn : 0 ≤ N) :
    ∃ m k : ℤ, W v m k = 0 ∧ N < m ∧ m%2=1 ∧ N < k := by
  obtain ⟨hv,m,k,w,hm,hm',hk⟩ := h
  obtain ⟨A,B,u,hA,hB,⟨a,ua⟩,⟨b,ub⟩⟩ := units v (9*N) hv (by omega)
  have hd : 0 < delta v := by unfold delta; omega
  have hb : 0 < b := by omega
  have ha : 0 ≤ a := by omega
  have hp := odd_of_unit A B (delta v) b u ub
  refine ⟨A*m+2*b*(9*k-4), k+a*(9*k-4)+2*delta v*b*m,
    (travel v m k A B a b u ua ub).trans w, ?_, ?_, ?_⟩
  · have h1 : A ≤ A*m := by nlinarith
    have h2 : 0 < 2*b*(9*k-4) := by
      have : 0 < 9*k-4 := by omega
      positivity
    omega
  · obtain ⟨q,r⟩ : ∃ q : ℤ, A=2*q+1 := ⟨A/2, by omega⟩
    rw [r]
    ring_nf
    omega
  · have h1 : a ≤ a*(9*k-4) := by nlinarith
    have h2 : 0 < 2*delta v*b*m := by positivity
    omega

theorem levels (N : ℤ) :
    ∃ v : ℤ, N < v ∧ 775 ≤ v ∧ v%18=1 ∧ Seed v := by
  have h : Seed 3758 := ⟨by norm_num,3,185,start,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨m,k,w,hm,hm',hk⟩ := grow h (|N|+10) (by positivity)
  have hv : N < other 3758 m ∧ 775 ≤ other 3758 m := by
    unfold other
    have h0 : 10 < m := by have := abs_nonneg N; omega
    have h1 := le_abs_self N
    have h2 : m^2 ≥ 10*m := by nlinarith
    omega
  refine ⟨other 3758 m, hv.1, hv.2, ?_, by omega, m,k, (exchange 3758 m k).trans w,
    by have := abs_nonneg N; omega, hm', by have := abs_nonneg N; omega⟩
  obtain ⟨q,r⟩ : ∃ q : ℤ, m=2*q+1 := ⟨m/2, by omega⟩
  unfold other
  rw [r]
  ring_nf
  omega

#print axioms grow
#print axioms levels

end ThreeCubesResearch.IX.Cross
