import Dec29ICNThueDivided
import Dec29ICNThueRank

/-! The two-dimensional differential system preserves both formal branches. -/
namespace ThreeCubesResearch.ICN.Thue
open PowerSeries
noncomputable section
local notation "δ" => PowerSeries.derivative ℚ

variable {r v w : S}

lemma Branch.dr (h : Branch r v w) : (3*r^2-1)*δ r = -4 := by
  have h4 : δ 4=0 := by simpa only [Nat.cast_ofNat] using Derivation.map_natCast (δ) 4
  have d := congrArg (δ) h.root
  simp only [map_add,map_sub,PowerSeries.derivative_pow,Derivation.leibniz,
    derivative_X,h4,smul_eq_mul,map_zero] at d
  norm_num at d
  linear_combination d

lemma Branch.simple (h : Branch r v w) : 3*r^2-1 ≠ 0 := by
  intro u
  have j := h.dr
  rw [u,zero_mul] at j
  have e := congrArg constantCoeff j
  rw [map_neg,map_zero,map_ofNat] at e
  norm_num at e

lemma Branch.r_diff (h : Branch r v w) : B*δ r = 4-36*X*r-6*r^2 := by
  apply mul_left_cancel₀ h.simple
  unfold B
  linear_combination (1-108*X^2)*h.dr + (18*r+108*X)*h.root

lemma Branch.v_diff (h : Branch r v w) : B*δ v=(6*r+72*X)*v := by
  have h3 : δ 3=0 := by simpa only [Nat.cast_ofNat] using Derivation.map_natCast (δ) 3
  have h2 : δ 2=0 := by simpa only [Nat.cast_ofNat] using Derivation.map_natCast (δ) 2
  have e : δ ((3*r^2-1)*v)=0 := by rcases h.mult with h|h <;> simp [h,h2]
  simp only [Derivation.leibniz,smul_eq_mul,map_sub,h3,PowerSeries.derivative_one,
    PowerSeries.derivative_pow] at e
  norm_num at e
  apply mul_left_cancel₀ h.simple
  linear_combination B*e - 6*r*v*h.r_diff + 18*v*h.root

def scale : Poly →+* Poly := Polynomial.compRingHom (4*Polynomial.X)
def val : Poly →+* S := Polynomial.coeToPowerSeries.ringHom.comp scale

lemma val_def (P : Poly) : val P = (scale P:S) := rfl

lemma val_X : val Polynomial.X=4*X := by
  have h : scale Polynomial.X=4*Polynomial.X := Polynomial.X_comp
  rw [val_def,h]
  show Polynomial.coeToPowerSeries.ringHom (4*Polynomial.X:Poly) = _
  rw [map_mul,map_ofNat,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

lemma val_D : val D=4*B := by
  unfold D B
  rw [map_sub,map_ofNat,map_mul,map_ofNat,map_pow,val_X]
  ring

lemma val_der (P : Poly) : δ (val P) = 4*val (Polynomial.derivative P) := by
  rw [val_def,PowerSeries.derivative_coe]
  have h : Polynomial.derivative (scale P)=4*scale (Polynomial.derivative P) := by
    change Polynomial.derivative (P.comp (4*Polynomial.X)) = 4*(Polynomial.derivative P).comp _
    rw [Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_X]
    norm_num
  rw [h]
  show Polynomial.coeToPowerSeries.ringHom (4*scale (Polynomial.derivative P)) = _
  rw [map_mul,map_ofNat]
  rfl

variable {P Q : ℕ → Poly}
lemma Jet.pval (h : Jet P Q) (i : ℕ) :
    ((i:S)+1)*val (P (i+1)) =
      B*δ (val (P i))+(72+216*(i:S))*X*val (P i)-4*val (Q i) := by
  have u := congrArg val (h.p i)
  simp only [map_sub,map_add,map_mul,map_ofNat,map_one,map_natCast,val_X,val_D] at u
  rw [val_der]
  linear_combination u

lemma Jet.qval (h : Jet P Q) (i : ℕ) :
    ((i:S)+1)*val (Q (i+1)) =
      B*δ (val (Q i))+(36+216*(i:S))*X*val (Q i)-6*val (P i) := by
  have u := congrArg val (h.q i)
  simp only [map_sub,map_add,map_mul,map_ofNat,map_one,map_natCast,val_X,val_D] at u
  rw [val_der]
  linear_combination u

theorem Jet.shift (h : Jet P Q) (hr : Branch r v w) (i : ℕ) :
    ((i:S)+1)*(v*(val (Q (i+1))*r-val (P (i+1)))) =
      B*δ (v*(val (Q i)*r-val (P i)))+216*(i:S)*X*(v*(val (Q i)*r-val (P i))) := by
  simp only [Derivation.leibniz,smul_eq_mul,map_sub]
  linear_combination v*r*h.qval i - v*h.pval i -
    (val (Q i)*r-val (P i))*hr.v_diff - v*val (Q i)*hr.r_diff

theorem Jet.integral_branch (h : Jet P Q) (hr : Branch r v w)
    (hp : val (P 0) ∈ O) (hq : val (Q 0) ∈ O) (j : ℕ) :
    val (Q j)*r-val (P j) ∈ O := by
  have g := integral_derivatives (f:=fun i => v*(val (Q i)*r-val (P i)))
    (h.shift hr) (O.mul_mem hr.vO (O.sub_mem (O.mul_mem hq hr.rO) hp)) j
  have z := O.mul_mem hr.wO g
  simpa only [←mul_assoc,hr.inv,one_mul] using z

theorem Jet.integral (h : Jet P Q) (hp : val (P 0) ∈ O) (hq : val (Q 0) ∈ O)
    (j : ℕ) : val (P j) ∈ O ∧ val (Q j) ∈ O := by
  obtain ⟨r,v,w,s,b,c,z,hr,hs,hz,h1⟩ := branches
  have u := h.integral_branch hr hp hq j
  have y := h.integral_branch hs hp hq j
  have qq : val (Q j) ∈ O := by
    have eq : val (Q j) = z*((val (Q j)*s-val (P j))-(val (Q j)*r-val (P j))) := by
      linear_combination -val (Q j)*h1
    rw [eq]
    exact O.mul_mem hz (O.sub_mem y u)
  have t := O.sub_mem (O.mul_mem qq hr.rO) u
  rw [sub_sub_cancel] at t
  exact ⟨t,qq⟩

#print axioms Branch.r_diff
#print axioms Branch.v_diff
#print axioms Jet.shift
#print axioms Jet.integral
end
end ThreeCubesResearch.ICN.Thue
