import Dec30VTSpacing

/-! At least one of the two negative slopes puts a mixed primitive row inside the central interval,
even if both slopes are written in lowest terms. -/
namespace ThreeCubesResearch.VT.Index.Space

open NX.Toric

set_option maxHeartbeats 2400000

variable {a b c d g h n A B C D G H N : ℤ}

theorem joint (r : Row n a b c d) (p : Primitive a b c)
    (ga : g∣a) (gd : g∣d) (hc : h∣c) (hd : h∣d) :
    (g*h)^2∣d*a*c := by
  obtain ⟨i,j,k,w⟩ := p
  obtain ⟨x,hx⟩ := ga
  obtain ⟨u,hu⟩ := gd
  obtain ⟨z,hz⟩ := hc
  obtain ⟨v,hv⟩ := hd
  have i₀ : (g*h)^2 ∣ d*a^2*c := ⟨x^2*v*z,by rw [hx,hv,hz];ring⟩
  have j₀ : (g*h)^2 ∣ d^4 := ⟨u^2*v^2,by
    rw [show d^4=d^2*d^2 by ring]
    linear_combination (d+g*u)*d^2*hu+g^2*u^2*(d+h*v)*hv⟩
  have k₀ : (g*h)^2 ∣ d*a*c^2 := ⟨u*x*z^2,by rw [hu,hx,hz];ring⟩
  rw [show d*a*c=i*(d*a^2*c)+j*d^4+k*(d*a*c^2) by
    linear_combination -d*a*c*w+j*d*r.cube]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right i₀ i) (dvd_mul_of_dvd_right j₀ j))
    (dvd_mul_of_dvd_right k₀ k)

theorem product (z : A*B*C=D^3) (w : (G*H)^2≤D*A*C)
    (b : A+C≤B+N) (e : 1≤B) (f : 1≤N)
    (x : 0≤A) (y : 0≤C) (t : 1≤D) :
    G^5≤D^3*A*N ∨ H^5≤D^3*C*N := by
  have l : A*C≤B^2*N^2 := by
    have q : A+C≤2*B*N := by nlinarith
    nlinarith only [sq_nonneg (A-C),pow_le_pow_left₀ (add_nonneg x y) q 2]
  have h : (A*C)^3≤D^7*N^4 := by
    calc
      _ ≤ (A*C)^2*(B^2*N^2) := by rw [pow_succ];gcongr
      _ = D^6*N^2 := by rw [show D^6=(D^3)^2 by ring,←z];ring
      _ ≤ _ := by gcongr <;> norm_num
  have q : (G^5*H^5)^2≤(D^3*A*N*(D^3*C*N))^2 := by
    calc
      _ = ((G*H)^2)^5 := by ring
      _ ≤ (D*A*C)^5 := by gcongr
      _ = D^5*(A*C)^2*(A*C)^3 := by ring
      _ ≤ D^5*(A*C)^2*(D^7*N^4) := by gcongr
      _ = _ := by ring
  by_contra! i
  have z₀ : D^3*A*N*(D^3*C*N)<G^5*H^5 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left i.2.le (by positivity))
      (mul_lt_mul_of_pos_right i.1 (lt_of_le_of_lt (by positivity) i.2))
  exact (not_lt.mpr q) (pow_lt_pow_left₀ z₀ (by positivity) (by decide : (2:ℕ)≠0))

theorem balance (r : Mixed n a b c d) (an : a*d<0) (nz : n≠0)
    (ga : g∣a) (gd : g∣d) (hc : h∣c) (hd : h∣d) :
    |g|^5≤ |d|^3* |a| * |n| ∨ |h|^5≤ |d|^3* |c| * |n| := by
  obtain ⟨x,y,z⟩ := r.row.nz r.dn
  have q := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero r.dn x) z))
    ((dvd_abs ..).mpr (joint r.row r.pr ga gd hc hd))
  rw [abs_mul,abs_mul] at q
  have w : (|g| * |h|)^2≤ |d| * |a| * |c| := by rw [←abs_mul,sq_abs];exact q
  have l : |a|+|c|≤ |b|+|n| := by
    have e : |a|+|c|=|a+c| := by
      rcases mul_neg_iff.mp an with u|u <;> rcases mul_neg_iff.mp r.sign with v|v
      · rw [abs_of_pos u.1,abs_of_pos v.1,abs_of_pos (add_pos u.1 v.1)]
      · omega
      · omega
      rw [abs_of_neg u.1,abs_of_neg v.1,abs_of_neg (add_neg u.1 v.1),neg_add]
    rw [e,show a+c= -b+n by linarith only [r.row.level]]
    simpa only [abs_neg] using abs_add_le (-b) n
  have k : |a| * |b| * |c|=|d|^3 := by
    rw [←abs_mul,←abs_mul,r.row.cube,abs_pow]
  exact product k w l (abs_pos.mpr y) (abs_pos.mpr nz) (abs_nonneg _) (abs_nonneg _)
    (abs_pos.mpr r.dn)

#print axioms joint
#print axioms balance

end ThreeCubesResearch.VT.Index.Space
