import Dec29ICNHessianMatrix

/-! Rationality of three coordinates from polarizations and a zero of their product. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1000000
noncomputable section

def prod3 (x : V ℝ) := x 0 * x 1 * x 2
def tr3 (x : V ℝ) := x 0 + x 1 + x 2
def pair3 (x : V ℝ) := x 0*x 1 + x 1*x 2 + x 2*x 0
def sq3 (x : V ℝ) := x 0^2 + x 1^2 + x 2^2
def dprod (z x : V ℝ) := z 1*z 2*x 0 + z 0*z 2*x 1 + z 0*z 1*x 2
def alt (z : V ℝ) := (z 0-z 1)*(z 1-z 2)*(z 2-z 0)
def cross (z x : V ℝ) := (z 2-z 1)*x 0+(z 0-z 2)*x 1+(z 1-z 0)*x 2
def width (z : V ℝ) := 3*sq3 z - tr3 z ^ 2
def coord (z : V ℝ) : V ℝ := ![z 2-z 1,z 0-z 2,z 1-z 0]

variable {K : Subfield ℝ}

private theorem two_mem (K : Subfield ℝ) : (2:ℝ) ∈ K := by
  simp

private theorem three_mem (K : Subfield ℝ) : (3:ℝ) ∈ K := by
  simp

theorem polar_tr {x : V ℝ} (hp : prod3 (1+x) ∈ K)
    (hm : prod3 (1-x) ∈ K) (hx : prod3 x ∈ K) : tr3 x ∈ K ∧ pair3 x ∈ K := by
  have ht : tr3 x = (prod3 (1+x)-prod3 (1-x))/2-prod3 x := by
    simp only [tr3,prod3,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
    ring
  have he : pair3 x = (prod3 (1+x)+prod3 (1-x))/2-1 := by
    simp only [pair3,prod3,Pi.add_apply,Pi.sub_apply,Pi.one_apply]
    ring
  rw [ht,he]
  exact ⟨K.sub_mem (K.div_mem (K.sub_mem hp hm) (two_mem K)) hx,
    K.sub_mem (K.div_mem (K.add_mem hp hm) (two_mem K)) K.one_mem⟩

theorem polar_sq {x : V ℝ} (ht : tr3 x ∈ K) (he : pair3 x ∈ K) : sq3 x ∈ K := by
  rw [show sq3 x=tr3 x ^2 - 2*pair3 x by unfold tr3 sq3 pair3; ring]
  exact K.sub_mem (K.pow_mem ht _) (K.mul_mem (two_mem K) he)

theorem polar_dot {z x : V ℝ} (hz : sq3 z ∈ K) (hx : sq3 x ∈ K)
    (ha : sq3 (z+x) ∈ K) : z ⬝ᵥ x ∈ K := by
  rw [show z ⬝ᵥ x=(sq3 (z+x)-sq3 z-sq3 x)/2 by
    simp only [vec3_dotProduct,sq3,Pi.add_apply]; ring]
  exact K.div_mem (K.sub_mem (K.sub_mem ha hz) hx) (two_mem K)

theorem polar_deriv {z x : V ℝ} (hp : prod3 (z+x) ∈ K) (hm : prod3 (z-x) ∈ K)
    (hx : prod3 x ∈ K) : dprod z x ∈ K := by
  rw [show dprod z x=(prod3 (z+x)-prod3 (z-x))/2-prod3 x by
    simp only [dprod,prod3,Pi.add_apply,Pi.sub_apply]; ring]
  exact K.sub_mem (K.div_mem (K.sub_mem hp hm) (two_mem K)) hx

private theorem width_mem {z : V ℝ} (ht : tr3 z ∈ K) (hq : sq3 z ∈ K) :
    width z ∈ K := K.sub_mem (K.mul_mem (three_mem K) hq) (K.pow_mem ht _)

theorem recover_alt {z x : V ℝ} (hz : prod3 z = 0)
    (ht : tr3 z ∈ K) (hp : pair3 z ∈ K) (hq : sq3 z ∈ K)
    (ha : tr3 x ∈ K) (hb : z ⬝ᵥ x ∈ K) (hd : dprod z x ∈ K)
    (hc : cross z x ∈ K) (hn : cross z x ≠ 0) :
    alt z ∈ K := by
  have he : alt z =
      (width z*dprod z x - (sq3 z * tr3 x - tr3 z * (z ⬝ᵥ x)) * pair3 z)/cross z x := by
    apply (eq_div_iff hn).mpr
    simp only [width,sq3,tr3,alt,dprod,cross,pair3,vec3_dotProduct,prod3] at *
    linear_combination (-3*(3*(z 0*x 0+z 1*x 1+z 2*x 2)-
      (z 0+z 1+z 2)*(x 0+x 1+x 2)))*hz
  rw [he]
  exact K.div_mem (K.sub_mem (K.mul_mem (width_mem ht hq) hd)
    (K.mul_mem (K.sub_mem (K.mul_mem hq ha) (K.mul_mem ht hb)) hp)) hc

private theorem pair_mem {a b : ℝ} (hs : a+b ∈ K) (hp : a*b ∈ K)
    (hd : a*b*(b-a) ∈ K) : a ∈ K ∧ b ∈ K := by
  by_cases h : a*b=0
  · rcases mul_eq_zero.mp h with ha|hb
    · rw [ha,zero_add] at hs
      exact ⟨ha.symm ▸ K.zero_mem,hs⟩
    rw [hb,add_zero] at hs
    exact ⟨hs,hb.symm ▸ K.zero_mem⟩
  have he : b-a ∈ K := by
    have hm := K.div_mem hd hp
    rwa [mul_comm (a*b),mul_div_cancel_right₀ _ h] at hm
  have h₁ : (a+b-(b-a))/2 ∈ K := K.div_mem (K.sub_mem hs he) (two_mem K)
  have h₂ : (a+b+(b-a))/2 ∈ K := K.div_mem (K.add_mem hs he) (two_mem K)
  rw [show (a+b-(b-a))/2=a by ring] at h₁
  rw [show (a+b+(b-a))/2=b by ring] at h₂
  exact ⟨h₁,h₂⟩

theorem recover_zero {z : V ℝ} (hz : prod3 z=0) (ht : tr3 z ∈ K)
    (hp : pair3 z ∈ K) (hd : alt z ∈ K) : ∀ i, z i ∈ K := by
  simp only [prod3,mul_eq_zero] at hz
  unfold tr3 at ht
  unfold alt at hd
  unfold pair3 at hp
  rcases hz with (hz|hz)|hz
  · simp only [hz,zero_add,zero_mul,mul_zero,add_zero] at ht hp
    have hh : z 1*z 2*(z 2-z 1) ∈ K := by
      rw [hz] at hd
      convert! hd using 1
      ring
    obtain ⟨ha,hb⟩ := pair_mem ht hp hh
    intro i
    fin_cases i
    · exact hz.symm ▸ K.zero_mem
    · exact ha
    · exact hb
  · simp only [hz,zero_add,zero_mul,mul_zero,add_zero] at ht hp
    rw [add_comm] at ht
    have hh : z 2*z 0*(z 0-z 2) ∈ K := by
      rw [hz] at hd
      convert! hd using 1
      ring
    obtain ⟨ha,hb⟩ := pair_mem ht hp hh
    intro i
    fin_cases i
    · exact hb
    · exact hz.symm ▸ K.zero_mem
    · exact ha
  · simp only [hz,zero_mul,mul_zero,add_zero] at ht hp
    have hh : z 0*z 1*(z 1-z 0) ∈ K := by
      rw [hz] at hd
      convert! hd using 1
      ring
    obtain ⟨ha,hb⟩ := pair_mem ht hp hh
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hz.symm ▸ K.zero_mem

theorem width_ne {z x : V ℝ} (h : cross z x ≠ 0) : width z ≠ 0 := by
  intro he
  have hs : (z 2-z 1)^2+(z 0-z 2)^2+(z 1-z 0)^2=0 := by
    unfold width sq3 tr3 at he
    linear_combination he
  have h₁ : z 2-z 1=0 := by nlinarith [sq_nonneg (z 0-z 2),sq_nonneg (z 1-z 0)]
  have h₂ : z 0-z 2=0 := by nlinarith [sq_nonneg (z 2-z 1),sq_nonneg (z 1-z 0)]
  have h₃ : z 1-z 0=0 := by nlinarith [sq_nonneg (z 2-z 1),sq_nonneg (z 0-z 2)]
  exact h (by simp [cross,h₁,h₂,h₃])

theorem recover_all {z x : V ℝ} (hw : width z ≠ 0)
    (hz : ∀ i, z i ∈ K) (ht : tr3 z ∈ K) (hq : sq3 z ∈ K)
    (ha : tr3 x ∈ K) (hb : z ⬝ᵥ x ∈ K) (hc : cross z x ∈ K) (i : I) :
    x i ∈ K := by
  have hm : coord z i ∈ K := by
    fin_cases i
    · exact K.sub_mem (hz 2) (hz 1)
    · exact K.sub_mem (hz 0) (hz 2)
    · exact K.sub_mem (hz 1) (hz 0)
  have he : x i = (sq3 z * tr3 x - tr3 z * (z ⬝ᵥ x) +
      (3*(z ⬝ᵥ x)-tr3 z*tr3 x)*z i + cross z x * coord z i)/width z := by
    apply (eq_div_iff hw).mpr
    fin_cases i <;> simp [coord,vec3_dotProduct,width,sq3,tr3,cross,I] <;> ring
  rw [he]
  exact K.div_mem (K.add_mem (K.add_mem (K.sub_mem (K.mul_mem hq ha) (K.mul_mem ht hb))
    (K.mul_mem (K.sub_mem (K.mul_mem (three_mem K) hb) (K.mul_mem ht ha)) (hz i)))
    (K.mul_mem hc hm)) (width_mem ht hq)

#print axioms polar_tr
#print axioms polar_sq
#print axioms polar_dot
#print axioms polar_deriv
#print axioms recover_alt
#print axioms recover_zero
#print axioms width_ne
#print axioms recover_all
end
end ThreeCubesResearch.ICN.Hessian
