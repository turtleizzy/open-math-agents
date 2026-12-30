import Dec30NXJGrid

/-! Elementary division with remainder for the norm x squared minus six times y squared. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

def N (x y : ℤ) := x^2-6*y^2

theorem nontrivial {x y : ℤ} (h : N x y=0) : x=0 ∧ y=0 := by
  unfold N at h
  by_cases t : y=0
  · exact ⟨by rw [t] at h;nlinarith,t⟩
  have d : y∣x :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp ⟨6,by linear_combination h⟩
  obtain ⟨k,rfl⟩ := d
  have m : k^2=6 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 t)
    linear_combination h
  rcases lt_or_ge k (-2) with i|i
  · have : k≤ -3 := by omega
    nlinarith
  rcases lt_or_ge k 3 with j|j
  · have : k≤2 := by omega
    nlinarith [mul_nonneg (show 0≤k+2 by omega) (show 0≤2-k by omega)]
  nlinarith

theorem center (a : ℤ) {d : ℤ} (hd : 0<d) :
    ∃ r e : ℤ, 0≤r ∧ 2*r≤d ∧ e^2=1 ∧ d ∣ a-e*r := by
  have n := Int.emod_nonneg a hd.ne'
  have l := Int.emod_lt_of_pos a hd
  have i := Int.emod_add_mul_ediv a d
  rcases le_or_gt (2*(a%d)) d with h|h
  · exact ⟨a%d,1,n,h,by decide,a/d,by linear_combination -i⟩
  exact ⟨d-a%d,-1,by omega,by omega,by decide,a/d+1,by linear_combination -i⟩

theorem reduce_pos {d r s : ℤ} (hd : 0<d) (hr : 0≤r) (ir : 2*r≤d)
    (hs : 0≤ s) (js : 2*s≤d) :
    ∃ i j : ℤ, |N (r+i*d) (s+j*d)|<d^2 := by
  have a : 4*r^2≤d^2 := by nlinarith
  have b : 4*s^2≤d^2 := by nlinarith
  rcases lt_or_ge (6*s^2-r^2) (d^2) with u|u
  · refine ⟨0,0,abs_lt.mpr ?_⟩
    unfold N
    constructor <;> nlinarith
  by_cases k : 2*r=d ∧ 6*s^2-r^2=d^2
  · have q : 3*s>d := by nlinarith [k.1,k.2]
    have z : 2*s<d := by nlinarith [k.1,k.2]
    refine ⟨1,-1,abs_lt.mpr ?_⟩
    unfold N
    constructor <;> nlinarith [k.2,congrArg (fun x => x*d) k.1,
      mul_lt_mul_of_pos_right q hd,mul_lt_mul_of_pos_right z hd]
  refine ⟨1,0,abs_lt.mpr ?_⟩
  unfold N
  constructor
  · nlinarith
  rcases lt_or_eq_of_le ir with h|h
  · nlinarith [mul_lt_mul_of_pos_right h hd]
  have v := lt_of_le_of_ne u (fun e => k ⟨h,e.symm⟩)
  nlinarith [mul_le_mul_of_nonneg_right ir hd.le]

theorem remainder (a b : ℤ) {d : ℤ} (hd : d≠0) :
    ∃ u v : ℤ, d∣a-u ∧ d∣b-v ∧ |N u v|<d^2 := by
  obtain ⟨r,e,h,i,j,m⟩ := center a (abs_pos.mpr hd)
  obtain ⟨s,f,t,l,k,n⟩ := center b (abs_pos.mpr hd)
  obtain ⟨x,y,z⟩ := reduce_pos (abs_pos.mpr hd) h i t l
  refine ⟨e*(r+x*|d|),f*(s+y*|d|),?_,?_,?_⟩
  · obtain ⟨g,p⟩ := m
    exact (abs_dvd d _).mp ⟨g-e*x,by linear_combination p⟩
  · obtain ⟨g,p⟩ := n
    exact (abs_dvd d _).mp ⟨g-f*y,by linear_combination p⟩
  unfold N at z ⊢
  rw [mul_pow,mul_pow,j,k,one_mul,one_mul]
  rwa [sq_abs] at z

#print axioms nontrivial
#print axioms remainder
end Toric.Six

end ThreeCubesResearch.NX
