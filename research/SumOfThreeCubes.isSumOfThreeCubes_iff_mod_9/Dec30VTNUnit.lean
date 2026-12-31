import Dec30VTNLift

/-! Large roots in the required residue, and lifting their small displacements. -/
namespace ThreeCubesResearch.VT.Quart

open NX.Toric

set_option maxHeartbeats 2200000

def root (u : ℤ) := 5+27*u
def base (u : ℤ) := 1+25*u+135*u^2+243*u^3

theorem parameter {m h : ℤ} (hm : 0 < m) (hh : 0≤h) :
    ∃ u : ℤ, h≤u ∧ IsCoprime (root u) (9*m) := by
  obtain ⟨i,q,g,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm.ne')
    3 (by decide)
  let v : ℤ := q
  have b : m=3^i*v := by
    have r : (m.natAbs:ℤ)=3^i*(q:ℤ) := by exact_mod_cast e
    rwa [Int.natCast_natAbs,abs_of_pos hm] at r
  have d : ¬3∣v := by unfold v;exact_mod_cast g
  have a : IsCoprime 3 v := by
    by_cases l : v%3=1
    · exact ⟨-(v/3),1,by omega⟩
    exact ⟨v/3+1,-1,by omega⟩
  have k : IsCoprime 27 v := by
    rw [show (27:ℤ)=3^3 by decide]
    exact a.pow_left
  obtain ⟨s,t,f⟩ := k
  let u := (-4*s)%v+v*h
  have vp : 0<v := by
    by_contra! l
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤3^i by positivity) l
    omega
  refine ⟨u,?_,?_⟩
  · have r := Int.emod_nonneg (-4*s) vp.ne'
    have c := mul_le_mul_of_nonneg_right (show 1≤v by omega) hh
    unfold u
    omega
  have r : IsCoprime (root u) 3 := ⟨-1,2+9*u,by unfold root;ring⟩
  have c : IsCoprime (root u) v := by
    refine ⟨1,-4*t+27*((-4*s)/v-h),?_⟩
    unfold root u
    linear_combination -4*f+27*(Int.emod_add_mul_ediv (-4*s) v)
  rw [b,show (9:ℤ)=3^2 by decide]
  exact r.pow_right.mul_right (r.pow_right.mul_right c)

variable {u i m : ℤ}

theorem start (u : ℤ) : Z (base u)=root u^3 := by
  unfold base Z root
  ring

theorem position (u m i : ℤ) : Z (base u+m*i)=root u^3+81*m*i := by
  unfold base Z root
  ring

theorem stable (p : IsCoprime (root u) (9*m)) (i : ℤ) :
    IsCoprime (Z (base u+m*i)) m ∧ Local m (Z (base u+m*i)) := by
  rw [position]
  constructor
  · rw [show 81*m*i=m*(81*i) by ring]
    exact (p.of_mul_right_right.pow_left).add_mul_left_left _
  apply Local.lower (m:=9*m) _ (dvd_mul_left _ _)
  obtain ⟨s,t,e⟩ := p
  have r : IsCoprime s (9*m) := ⟨root u,t,by linear_combination e⟩
  apply Local.unscale _ r
  exact deep (dvd_mul_right _ _) ⟨s^3*9*i-t*(1+s*root u+(s*root u)^2),
    by linear_combination (1+s*root u+(s*root u)^2)*e⟩

theorem global (p : 0 < m) (k : 0 ≤ i) (l : m*i ≤ u) :
    Cube (Z (base u+m*i)) ↔ i=0 := by
  rw [position]
  constructor
  · rintro ⟨t,h⟩
    by_contra ni
    have z : 0 < m*i := mul_pos p (lt_of_le_of_ne k (Ne.symm ni))
    have q : root u^3<t^3 := by linarith
    have w : t^3<(root u+1)^3 := by
      have a : 81*m*i≤3*root u := by unfold root;linarith
      nlinarith [sq_nonneg (root u)]
    have s := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
    have := s.lt_iff_lt.mp q
    have := s.lt_iff_lt.mp w
    omega
  rintro rfl
  exact ⟨root u,by ring⟩

#print axioms parameter
#print axioms stable
#print axioms global

end ThreeCubesResearch.VT.Quart
