import Dec30IXCrossMoves

/-! A short interval containing many distinct products of two admissible indices. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 900000

def Move.limit (u : Move) :=
  13678328*u.a^2 + 607877038188772416*u.b^2 + 5990943524064 +
    88879158360*u.b^2 + 10000

def Move.product (u : Move) (r : ℤ) :=
  (index r)^2 - u.b^2*(88879158360*r^2 - 607877038188772416*u.b^2 - 5990943524064)

variable {r q N : ℤ}

theorem product_identity (u : Move) (e : Frame r q) :
    index (u.a*r+u.b*q) * index (u.a*r-u.b*q) = u.product r := by
  have h1 : u.a^2*r^2-u.b^2*q^2 = r^2+13678328*u.b^2 := by
    linear_combination r^2*u.eqn - u.b^2*e.eqn
  have h2 : u.a^2*r^2+u.b^2*q^2 = r^2+405858*u.b^2*r^2-13678328*u.b^2 := by
    linear_combination r^2*u.eqn + u.b^2*e.eqn
  rw [show index (u.a*r+u.b*q) * index (u.a*r-u.b*q) =
    57^2*(u.a^2*r^2-u.b^2*q^2)^2 - (2*57*3842)*(u.a^2*r^2+u.b^2*q^2) + 3842^2 by
      unfold index; ring,h1,h2]
  unfold Move.product index
  ring

theorem Move.bounds (u : Move) (h : u.limit ≤ N) :
    10000 ≤ N ∧ 13678328*u.a^2 ≤ N ∧
    607877038188772416*u.b^2 + 5990943524064 ≤ N ∧
    88879158360*u.b^2 ≤ N := by
  unfold Move.limit at h
  have := sq_nonneg u.a
  have := sq_nonneg u.b
  omega

theorem Move.interval (u : Move) (h : u.limit ≤ N) (t : 2*N < r^2) :
    r^4 < u.product r ∧
    (index r)^2 - N*r^2 ≤ u.product r ∧ u.product r ≤ (index r)^2 := by
  obtain ⟨hn,_,h1,h2⟩ := u.bounds h
  have h3 : 0 ≤ 88879158360*r^2 - 607877038188772416*u.b^2 - 5990943524064 := by
    omega
  have h4 : u.b^2*(88879158360*r^2 - 607877038188772416*u.b^2 - 5990943524064)
      ≤ N*r^2 := by
    have hb := sq_nonneg u.b
    calc
      _ ≤ u.b^2*(88879158360*r^2) := mul_le_mul_of_nonneg_left (by omega) hb
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  have h5 : (index r)^2 - N*r^2 ≤ u.product r := by unfold product; omega
  refine ⟨lt_of_lt_of_le ?_ h5, h5, ?_⟩
  · have g : 2*r^2 ≤ index r := by unfold index; omega
    have g2 := pow_le_pow_left₀ (show 0 ≤ 2*r^2 by positivity) g 2
    have g3 := mul_lt_mul_of_pos_right (show N < r^2 by omega) (show 0 < r^2 by omega)
    nlinarith only [g2,g3,show 0 ≤ r^4 by positivity]
  · unfold product
    exact sub_le_self _ (mul_nonneg (sq_nonneg u.b) h3)

theorem product_injective (u v : Move) (hu : u.limit ≤ N) (hv : v.limit ≤ N)
    (_t : 2*N < r^2) (h : u.product r = v.product r) : u = v := by
  have q : (u.b^2-v.b^2) *
      (88879158360*r^2 - 607877038188772416*(u.b^2+v.b^2) - 5990943524064) = 0 := by
    unfold Move.product at h
    linear_combination -h
  have h1 := (u.bounds hu).2.2.1
  have h2 := (v.bounds hv).2.2.1
  rcases mul_eq_zero.mp q with q|q
  · apply Move.by_b
    nlinarith only [q,u.pb,v.pb]
  · omega

#print axioms product_identity
#print axioms Move.interval
#print axioms product_injective

end ThreeCubesResearch.IX.Cross
