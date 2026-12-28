import Dec27GEOrbitPair

/-! Quantitative separation and positivity of the remaining discriminant. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {n u p a Z B e : ℤ}

theorem delta (hn : |n| < |p|^3) (hu : (a+2)*|p| < |u|) (sg : u*p<0)
    (eq : n=u^3+(a^3+1)*p^3-3*u*p*Z) : 0<p^2-4*u*(a*u+a^2*p+Z) := by
  have h : 3*p*(p^2-4*u*(a*u+a^2*p+Z))=4*n-4*(u+a*p)^3-p^3 := by linear_combination -4*eq
  have mono := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow (R:=ℤ)
  rcases mul_neg_iff.mp sg with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [abs_of_neg h2,abs_of_pos h1] at hu
    rw [abs_of_neg h2] at hn
    have c := mono (show -2*p<u+a*p by linarith only [hu])
    by_contra! le
    have d := mul_nonneg_of_nonpos_of_nonpos
      (show 3*p≤0 by omega) le
    nlinarith only [h,c,hn,d,le_abs_self n,pow_pos (neg_pos.mpr h2) 3]
  · rw [abs_of_pos h2,abs_of_neg h1] at hu
    rw [abs_of_pos h2] at hn
    have c := mono (show u+a*p< -2*p by linarith only [hu])
    by_contra! le
    have d := mul_nonpos_of_nonneg_of_nonpos
      (show 0≤3*p by omega) le
    nlinarith only [h,c,hn,d,neg_le_abs n,show 0<p^3 by positivity]

variable {H : ℤ} {K L : ℕ} {r : State ℤ}

theorem grow (hn : 1<n) (h : Anchored n B e H p u r K L) (hb : 2≤B) (hh : n^2≤H)
    (ha : a+2≤H) :
    H< |p| ∧ H*p^2< |u| ∧ u*p<0 ∧ |n| < |p|^3 ∧ (a+2)*|p| < |u| := by
  have q := h.pair
  have lx := h.tall
  have hi : 4≤n^2 := by nlinarith
  have x4 : 4< |r.x| := by omega
  have yp : r.y*p= |r.x|^3-n^2 := by
    rw [abs_of_neg h.neg]
    linear_combination -q.first
  have ly : |r.y| ≤ |r.x| := h.order
  have hx : |r.x|^2 ≤ |p| := by
    by_contra! lt
    have a := mul_le_mul ly (show |p| ≤ |r.x|^2-1 by omega)
      (abs_nonneg p) (abs_nonneg r.x)
    rw [←abs_mul] at a
    nlinarith only [a,yp,le_abs_self (r.y*p),hh,lx]
  have hp : H< |p| := by nlinarith
  have pn : |n| < |p|^3 := by
    rw [abs_of_pos (show 0<n by omega)]
    have pn : n< |p| := by nlinarith
    have le := mul_nonneg (show 0≤ |p|-1 by omega) (sq_nonneg |p|)
    nlinarith
  have y : |p|^3 < |r.x| *|u| := by
    have t := abs_sub_abs_le_abs_sub (B*p^3) n
    rw [q.second,abs_mul,abs_mul,abs_pow,abs_of_pos (show 0<B by omega)] at t
    have v := mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg p) 3)
    omega
  have ux : H*p^2< |u| := by
    apply lt_of_mul_lt_mul_left _ (abs_nonneg r.x)
    apply lt_of_le_of_lt _ y
    rw [←mul_assoc,show |p|^3= |p| *p^2 by rw [pow_succ',sq_abs]]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hx,lx,mul_nonneg (abs_nonneg r.x) (show 0≤ |r.x|-H by omega)])
      (sq_nonneg p)
  have gu : (a+2)*|p| < |u| := by
    apply lt_of_le_of_lt _ ux
    have e : |p| ≤ p^2 := by
      rw [←sq_abs]
      nlinarith
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg p)).trans
      (mul_le_mul_of_nonneg_left e (by omega))
  have sg : u*p<0 := by
    by_contra! ge
    have d := mul_nonpos_of_nonpos_of_nonneg h.neg.le ge
    rw [←mul_assoc,←q.second] at d
    have w : n*p < p^4 := by
      have f := (mul_lt_mul_of_pos_right pn (show 0< |p| by omega))
      rw [←abs_mul,←pow_succ,show |p|^4=p^4 by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]] at f
      exact (le_abs_self _).trans_lt f
    have v := mul_le_mul_of_nonneg_right hb (show 0≤p^4 by positivity)
    nlinarith only [d,w,v,show 0≤p^4 by positivity]
  exact ⟨hp,ux,sg,pn,gu⟩

#print axioms grow
#print axioms delta
end ThreeCubesResearch.GURec.State.Shift.Orbit
