import Dec30NXRootBound

/-! Explicit coordinate bounds for nondegenerate rows with bounded pair sum. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

def depth (n M : ℤ) := |4*n|+M^3
def width (n M : ℤ) := M+depth n M+4*(depth n M)^3

theorem le_square (u : ℤ) : |u|≤u^2 := by
  rcases eq_or_ne u 0 with h|h
  · simp [h]
  have := abs_pos.mpr h
  rw [←sq_abs]
  exact le_self_pow₀ (by omega) (by decide)

theorem Row.box {n M x c A r B : ℤ} (h : Row n x c A r B)
    (hc : c≤M) (hne : 4*n≠c^3) :
    |x|≤depth n M ∧ |A|≤depth n M+4*(depth n M)^3 := by
  have cp := h.bc
  have big : |4*n-c^3|≤depth n M := by
    unfold depth
    have a := abs_sub (4*n) (c^3)
    rw [abs_pow,abs_of_pos cp] at a
    exact a.trans (by linarith only [pow_le_pow_left₀ cp.le hc 3])
  obtain ⟨v,_,he,hr⟩ := h.factor
  obtain ⟨t,_,_,hs,_⟩ := h.translate he hr
  have tp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have s : t^2≤|4*n-c^3| := by
    exact Int.le_of_dvd tp (by rw [dvd_abs,hs];exact dvd_mul_right _ _)
  have ts : |t+3*x|≤|4*n-c^3| := by
    exact Int.le_of_dvd tp (by rw [abs_dvd,dvd_abs,hs];exact dvd_mul_left _ _)
  have xb : |x|≤depth n M := by
    have a := abs_le.mp ((le_square t).trans s)
    have b := abs_le.mp ts
    apply abs_le.mpr
    constructor <;> omega
  refine ⟨xb,?_⟩
  have aw : A^2≤3*c*A^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by omega)
  have k := pow_le_pow_left₀ (abs_nonneg x) xb 3
  rw [←abs_pow] at k
  have line := h.level
  linarith only [le_square A,aw,k,line,neg_le_abs (x^3),le_abs_self (4*n-c^3),big]

theorem inside {n M x y z : ℤ} (h : x^3+y^3+z^3=n)
    (hp : 0<y+z) (hs : Supports x y z) (hc : y+z≤M) (hne : 4*n≠(y+z)^3) :
    |x|≤width n M ∧ |y|≤width n M ∧ |z|≤width n M := by
  obtain ⟨r,B,hr⟩ := hs.row h hp
  obtain ⟨hb,ha⟩ := hr.box hc hne
  have mp : 0<M := hp.trans_le hc
  have dp : 0≤depth n M := by unfold depth;positivity
  unfold width
  have := abs_le.mp ha
  have : 0≤(depth n M)^3 := by positivity
  rw [abs_le,abs_le,abs_le]
  have := abs_le.mp hb
  omega

#print axioms Row.box
#print axioms inside
end Root

end ThreeCubesResearch.NX
