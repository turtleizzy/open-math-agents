import Dec29GridDetRigid

/-! A strict norm bound forces equality of the two integer coordinates. -/
namespace ThreeCubesResearch.GridDet

variable {m n a b c : ℤ}

def Y (n a b c : ℤ) := 2*n^2*c^3-9*n*c*a*b+a^3+n*b^3
def J (n a b : ℤ) := a^3-n*b^3
def cost (n a b c : ℤ) := 2*(Y n a b c)^2 + 25*(J n a b)^2

theorem cost_formula (n a b c : ℤ) :
    size n a b ((n:ℚ)*c)=(n:ℚ)^2*cost n a b c := by
  unfold size tracePart cost Y J
  push_cast
  ring

theorem sum_multiple (hb : 2*m ∣ b) (hc : (2*m)^2 ∣ c) :
    8*m^3 ∣ Y n a b c - J n a b := by
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨C,rfl⟩ := hc
  refine ⟨16*m^3*n^2*C^3-9*n*C*a*B+2*n*B^3,?_⟩
  unfold Y J
  ring

theorem abs_dvd {x y : ℤ} (hy : y≠0) (h : x ∣ y) : |x|≤|y| := by
  exact Int.le_of_dvd (abs_pos.mpr hy) (by simpa using h)

theorem close (hm : 1 < m) (ha : m ∣ a-1) (hb : 2*m ∣ b) (hc : (2*m)^2 ∣ c)
    (h : cost n a b c < 27*(m-1)^6) :
    Y n a b c=J n a b ∧ 0 < |J n a b| ∧ |J n a b| <(m-1)^3 := by
  have he : Y n a b c=J n a b := by
    by_contra hh
    have hv := abs_dvd (sub_ne_zero.mpr hh) (sum_multiple (n:=n) (a:=a) hb hc)
    have hv2 : |8*m^3|^2≤|Y n a b c - J n a b|^2 := by gcongr
    rw [sq_abs,sq_abs] at hv2
    unfold cost at h
    have hpow : (m-1)^6 ≤ m^6 := by gcongr;omega
    nlinarith only [h,hv2,hpow,sq_nonneg (Y n a b c+J n a b),sq_nonneg (J n a b),
      show 0 ≤ m^6 by positivity]
  have hn : J n a b≠0 := by
    have hd : m ∣ J n a b-1 := by
      obtain ⟨r,hr⟩ := ha
      obtain ⟨s,rfl⟩ := hb
      refine ⟨r*(a^2+a+1)-8*n*m^2*s^3,?_⟩
      unfold J
      linear_combination (a^2+a+1)*hr
    intro hz
    rw [hz] at hd
    have hh := abs_dvd (by decide : (0:ℤ)-1≠0) hd
    norm_num at hh
    exact hm.not_ge ((le_abs_self m).trans hh)
  refine ⟨he,abs_pos.mpr hn,?_⟩
  unfold cost at h
  rw [he] at h
  by_contra h'
  have hh : ((m-1)^3)^2≤|J n a b|^2 := by gcongr;omega
  rw [sq_abs] at hh
  nlinarith only [h,hh]

#print axioms cost_formula
#print axioms sum_multiple
#print axioms abs_dvd
#print axioms close

end ThreeCubesResearch.GridDet
