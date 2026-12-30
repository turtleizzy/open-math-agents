import Dec30QCNormCube

/-! Clearing denominators on the branch with integral level and integral pair sum. -/
namespace ThreeCubesResearch.QC

namespace Norm

private theorem large_disc {n m v : ℚ} {a b : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hp : m+n ≠ 0) (hb : b ≠ 0) (hv : v = (a:ℚ)/b)
    (hc : n*(2*v+1)+m*v*(v+2) = 0) : 3 < D a b := by
  have h (r : ℚ) (he : (a:ℚ)=r*b) : n*(2*r+1)+m*r*(r+2)=0 := by
    have e : v=r := hv.trans ((div_eq_iff (by exact_mod_cast hb : (b:ℚ)≠0)).mpr he)
    rwa [← e]
  refine large ?_ hb ?_ ?_ ?_ ?_
  · intro e
    exact hn (by linarith [h 0 (by rw [e];simp)])
  · intro e
    have e' : (a:ℚ)+b=0 := by exact_mod_cast e
    exact hp (by linarith [h (-1) (by linarith)])
  · intro e
    exact hp (by linarith [h 1 (by rw [e,one_mul])])
  · intro e
    have e' : (a:ℚ)+2*b=0 := by exact_mod_cast e
    exact hn (by linarith [h (-2) (by linarith)])
  · intro e
    have e' : 2*(a:ℚ)+b=0 := by exact_mod_cast e
    exact hm (by linarith [h (-1/2) (by linarith)])

private theorem clear_disc {v : ℚ} {s n a b : ℤ} (hb : b ≠ 0) (hv : v = (a:ℚ)/b)
    (h : (s:ℚ)^3*(v+2)*(v^2+v+1)^3 = 27*v^2*(v+1)^3*(2*v^2-v+2)*n) :
    s^3*(a+2*b)*D a b^3 = 27*a^2*(a+b)^3*E a b*n := by
  have hp : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  rw [hv] at h
  field_simp at h
  apply Int.cast_injective (α:=ℚ)
  unfold D E
  push_cast
  linear_combination h

theorem disc_cube {m v : ℚ} {n s : ℤ} (hn : (n:ℚ) ≠ 0) (hm : m ≠ 0)
    (hp : m+n ≠ 0) (hc : (n:ℚ)*(2*v+1)+m*v*(v+2) = 0)
    (h : (s:ℚ)^3*(v+2)*(v^2+v+1)^3 = 27*v^2*(v+1)^3*(2*v^2-v+2)*n) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ)^3 ∣ n := by
  have hb : (v.den:ℤ) ≠ 0 := by exact_mod_cast v.den_pos.ne'
  have hv : v = (v.num:ℚ)/(v.den:ℤ) := by simpa using (Rat.num_div_den v).symm
  obtain ⟨p,hp,h₃,hd⟩ := away_three v.isCoprime_num_den (large_disc hn hm hp hb hv hc)
  exact ⟨p,hp,split hp h₃ v.isCoprime_num_den hd,
    cube hp h₃ v.isCoprime_num_den hd (clear_disc hb hv h)⟩

#print axioms disc_cube

end Norm

end ThreeCubesResearch.QC
