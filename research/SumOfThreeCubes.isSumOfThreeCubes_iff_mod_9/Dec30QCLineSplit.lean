import Dec30QCLineUnity
import Dec30QCLineSpin

/-! A direction with simple reduction at every sufficiently large split prime. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p : ℕ} [Fact p.Prime]

structure Ram (u : Bool) (a b M : ZMod p) : Prop where
  sz : size a b ≠ 0
  unit : M ≠ 0
  tilt : real u a b-2*imag u a b ≠ 0
  sum : real u a b+imag u a b ≠ 0
  zero : (size a b)^3=9*M^3*imag u a b

theorem ram (u : Bool) (a b d : ZMod p) (hd : d ≠ 0)
    (hn : size a b ≠ 0) (hk : (real u a b-2*imag u a b)*(real u a b+imag u a b)≠0)
    (he : 9*imag u a b=d^3) : ∃ M, Ram u a b M := by
  refine ⟨size a b/d,hn,div_ne_zero hn hd,left_ne_zero_of_mul hk,right_ne_zero_of_mul hk,?_⟩
  rw [mul_right_comm,he,←mul_pow,mul_div_cancel₀ _ hd]

theorem split_aux {a b w x t d : ZMod p} (u : Bool)
    (hw : w^2+w+1=0) (hJ : w≠w^2) (ht : t≠0) (hd : d≠0)
    (hx : x^2+x+1≠0) (hu : twist u (w^2) ≠ 0)
    (ha : a+b*w=t) (hb : a+b*w^2=1)
    (hc : x*twist u (w^2) = -twist u w*t^3)
    (he : (x+1)*(9*twist u (w^2)) = -(w-w^2)*d^3) :
    ∃ M, Ram u a b M := by
  have u₁ : real u a b+w*imag u a b= -x*twist u (w^2) := by
    rw [at_root hw,ha]
    linear_combination hc
  have u₂ : real u a b+w^2*imag u a b=twist u (w^2) := by
    rw [at_root (conj hw),hb,one_pow,mul_one]
  apply ram u a b d hd
  · rw [←mult hw,mul_comm w b,mul_comm (w^2) b,ha,hb,mul_one]
    exact ht
  · rw [←quad hw,u₁,u₂]
    convert mul_ne_zero hx (pow_ne_zero 2 hu) using 1
    ring
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hJ)
    linear_combination 9*u₁-9*u₂-he

theorem split_ram (hp : 43≤p) (h : p%3=1) (u : Bool) :
    ∃ a b M : ZMod p, Ram u a b M := by
  have hm : p-1=3*(p/3) := by omega
  obtain ⟨w,hw,hJ⟩ := unity hp hm
  have hw₀ : w≠0 := by intro e; simp [e] at hw
  have tw {z : ZMod p} (hz : z≠0) : twist u z ≠ 0 := by
    unfold twist
    split
    · exact pow_ne_zero _ hz
    · exact one_ne_zero
  have hv := tw (pow_ne_zero 2 hw₀)
  have h₉ : (9 : ZMod p) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 9 p).mp (by simpa using e))
  obtain ⟨x,t,d,_,hx,ht,hd,hc,he⟩ := separated hp hm
    (div_ne_zero (neg_ne_zero.mpr (tw hw₀)) hv)
    (div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hJ)) (mul_ne_zero h₉ hv))
  let b := (t-1)/(w-w^2)
  have hb : b*(w-w^2)=t-1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hJ)
  refine ⟨1-b*w^2,b,split_aux u hw hJ ht hd hx hv ?_ ?_ ?_ ?_⟩
  · linear_combination hb
  · ring
  · rw [hc,mul_right_comm,div_mul_cancel₀ _ hv]
  · rw [he,mul_right_comm,div_mul_cancel₀ _ (mul_ne_zero h₉ hv)]

#print axioms ram
#print axioms split_aux
#print axioms split_ram

end Line

end ThreeCubesResearch.QC
