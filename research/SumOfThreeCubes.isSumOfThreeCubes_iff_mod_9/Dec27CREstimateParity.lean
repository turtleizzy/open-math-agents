import Dec28BalanceSeed

/-! The raw ratio stays a fixed distance from every integer cube-sum
coefficient because the starting residual is odd. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate

variable {n C D e k : ℤ}

theorem seed_large (f : Frame n k C D e) :
    160<k ∧ 17*|n|≤k^3 ∧ 11664*n^2<k^3 := by
  have h := f.big
  have zero := abs_nonneg n
  have pk : 160<k := by omega
  have low : k≤k^3 := by simpa using pow_le_pow_right₀ (show 1≤k by omega) (by decide : 1≤3)
  have sq := pow_le_pow_left₀ (show 0≤80*|n| by positivity) (show 80*|n|≤k by omega) 2
  rw [mul_pow,sq_abs] at sq
  have t := mul_lt_mul_of_pos_right pk (sq_pos_of_pos (show 0<k by omega))
  exact ⟨pk,by omega,by nlinarith [sq_nonneg n]⟩

theorem raw_almost (f : Frame n k C D e) :
    2*|64*C^3-(k^3+27*n)*D^3| < D^3 := by
  obtain ⟨pk,a,hn⟩ := seed_large f
  have p : 0<k := by omega
  have pos := abs_nonneg n
  have above := le_abs_self n
  have k3 : |n|≤k^3 := by omega
  have term : |10*k^6+16*n*k^3+n^2|≤27*k^6 := by
    have tr := abs_add_le (10*k^6+16*n*k^3) (n^2)
    have h := abs_add_le (10*k^6) (16*n*k^3)
    rw [abs_of_nonneg (by positivity : 0≤10*k^6),abs_mul,abs_mul,
      abs_of_pos (by decide : (0:ℤ)<16),abs_of_pos (by positivity : 0<k^3)] at h
    rw [abs_of_nonneg (sq_nonneg n)] at tr
    have t := pow_le_pow_left₀ (abs_nonneg n) k3 2
    rw [sq_abs] at t
    nlinarith [mul_le_mul_of_nonneg_right k3 (show 0≤k^3 by positivity)]

  have eq : e^3*(64*C^3-(k^3+27*n)*D^3)=
      64*27*n^2*(10*k^6+16*n*k^3+n^2) := by
    rw [show e^3*(64*C^3-(k^3+27*n)*D^3)=
        64*(e*C)^3-(k^3+27*n)*(e*D)^3 by ring,f.c,f.d]
    ring
  have pk3 : 0<k^3 := by positivity
  have hi := pow_le_pow_left₀ pk3.le
    (show k^3≤2*(k^3-n) by omega) 3
  have up := mul_lt_mul_of_pos_right hn (show 0<k^6 by positivity)
  have lt : 2*27*n^2 * |10*k^6+16*n*k^3+n^2| < (k^3-n)^3 := by
    have u := mul_le_mul_of_nonneg_left term (sq_nonneg n)
    linarith only [u,hi,up]
  have pe := f.pos
  apply lt_of_mul_lt_mul_left _ (show 0≤e^3 by positivity)
  rw [mul_left_comm (e^3) 2,←abs_of_pos (pow_pos pe 3),←abs_mul,eq,
    abs_mul,abs_of_nonneg (by positivity : 0≤64*27*n^2),abs_of_pos (pow_pos pe 3),
    ←mul_pow,f.d]
  linarith

theorem nearest_gap (f : Frame n k C D e) (s : ℤ) :
    D^3≤128*|C^3-D^3*s| := by
  have nd : ¬(2:ℤ)∣k^3-n := by
    intro h
    have h₂ : (2:ℕ)=1 := f.split 2 Nat.prime_two h
    omega
  have n0 : k^3+27*n-64*s≠0 := by omega
  have pd := f.ratio.1
  have lower := le_mul_of_one_le_left (show 0≤D^3 by positivity)
    (show 1≤|k^3+27*n-64*s| by have := abs_pos.mpr n0;omega)
  rw [←abs_of_nonneg (show 0≤D^3 by positivity),←abs_mul] at lower
  have tr := abs_sub (64*(C^3-D^3*s)) (64*C^3-(k^3+27*n)*D^3)
  rw [show 64*(C^3-D^3*s)-(64*C^3-(k^3+27*n)*D^3)=
      (k^3+27*n-64*s)*D^3 by ring,abs_mul (64:ℤ),abs_of_pos (by decide : (0:ℤ)<64)] at tr
  have al := raw_almost f
  have := le_abs_self (D^3)
  linarith

#print axioms nearest_gap
end ThreeCubesResearch.CubicBalance.CREstimate
