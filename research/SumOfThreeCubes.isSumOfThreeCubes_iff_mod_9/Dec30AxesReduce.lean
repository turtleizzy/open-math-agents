import Dec30LadderScale

/-! Removing the integer content at a prime power and rounding the precision. -/
namespace ThreeCubesResearch.Axes

open Ladder

variable {x y u v d r : ℤ} {B H p X Y i j b : ℕ}

theorem primitive (nz : x≠0 ∨ y≠0) :
    ∃ d u v : ℤ, d≠0 ∧ IsCoprime u v ∧ x=d*u ∧ y=d*v := by
  have g : 0< Int.gcd x y := nz.elim (Int.gcd_pos_of_ne_zero_left y)
    (Int.gcd_pos_of_ne_zero_right x)
  obtain ⟨a,c,w,e,f⟩ := Int.exists_gcd_one g
  exact ⟨Int.gcd x y,a,c,by positivity,Int.isCoprime_iff_nat_coprime.mpr w,
    e.trans (mul_comm ..),f.trans (mul_comm ..)⟩

theorem content (k : IsCoprime u v) (h : x*v=y*u) : ∃ a : ℤ, x=a*u ∧ y=a*v := by
  obtain ⟨r,s,e⟩ := k
  refine ⟨r*x+s*y,?_,?_⟩
  · linear_combination s*h-x*e
  · linear_combination -r*h-y*e

theorem cancel_prime (hp : p.Prime) (e : B=p^i) (f : H=p^j)
    (n : d≠0) (a : |d|≤(B:ℤ)) (w : (↑(B*H:ℕ):ℤ)∣d*r) : (H:ℤ)∣r := by
  have dn : 0< d.natAbs := Int.natAbs_pos.mpr n
  have z := Int.natCast_dvd.mp w
  rw [Int.natAbs_mul,←Nat.dvd_gcd_mul_iff_dvd_mul] at z
  have q := Nat.gcd_dvd_left (B*H) d.natAbs
  rw [show B*H=p^(i+j) by rw [e,f,pow_add]] at q
  obtain ⟨s,_,l⟩ := (Nat.dvd_prime_pow hp).mp q
  rw [pow_add,←e,←f] at l
  have low : (B*H).gcd d.natAbs≤ B := by
    apply (Nat.gcd_le_right _ dn).trans
    rw [←Int.natCast_natAbs] at a
    exact_mod_cast a
  have t : (B*H).gcd d.natAbs∣B := by
    rw [l,e] at low ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp low)
  exact Int.natCast_dvd.mpr ((Nat.mul_dvd_mul_iff_left (show 0< B by rw [e];exact pow_pos hp.pos _)).mp
    (z.trans (mul_dvd_mul_right t _)))

theorem cut_scale (hp : p.Prime) (e : X=p^i) (n : d≠0)
    (a : |d|≤(X:ℤ)^(2*m b)) :
    ∃ j k : ℕ, X=p^j*p^k ∧ |d|≤((p:ℤ)^j)^(depth b) ∧
      ((p:ℤ)^j)^(depth b)≤(p:ℤ)^(depth b)*|d| := by
  have x : 1≤(X:ℤ) := by rw [e];exact_mod_cast one_le_pow₀ hp.pos
  have w := a.trans (pow_le_pow_right₀ x (show 2*m b≤ depth b by unfold depth;omega))
  rw [e,Nat.cast_pow] at w
  have v : ∃ j : ℕ, |d|≤((p:ℤ)^j)^(depth b) := ⟨i,w⟩
  let j := Nat.find v
  have u : j≤ i := Nat.find_min' v w
  refine ⟨j,i-j,by rw [←pow_add,Nat.add_sub_of_le u,e],Nat.find_spec v,?_⟩
  have pp := hp.pos
  by_cases f : j=0
  · rw [f,pow_zero,one_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by omega))
      (show 1≤ |d| from abs_pos.mpr n)
  have r := lt_of_not_ge (Nat.find_min v (show j-1< j by omega))
  rw [show (p:ℤ)^j=p*(p:ℤ)^(j-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],mul_pow]
  exact mul_le_mul_of_nonneg_left r.le (by positivity)

#print axioms primitive
#print axioms cancel_prime
#print axioms cut_scale

end ThreeCubesResearch.Axes
