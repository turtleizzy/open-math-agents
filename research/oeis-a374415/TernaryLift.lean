import Mathlib
import DyadicLift

namespace A374415

def oct (x : ℤ) : ℤ := 3*x^2-2*x

private theorem root3 (A B r : ℤ) (e : ℕ)
    (hunit : ∀ z : ℤ, IsCoprime 3 (A*z+B)) :
    ∃ w : ℤ, 0 ≤ w ∧ w < 3^e ∧ A*w^2+B*w ≡ r [ZMOD 3^e] := by
  let R := ZMod (3^e)
  let f : R → R := fun x => A*x^2+B*x
  have hi : Function.Injective f := by
    intro x y heq
    have hu0 : IsUnit (((A*(x.val+y.val : ℤ)+B) : ℤ) : R) := by
      rw [ZMod.coe_int_isUnit_iff_isCoprime]
      push_cast
      exact (hunit _).pow_left
    have hu : IsUnit ((A:R)*(x+y)+B) := by simpa [R] using hu0
    have hz : (x-y)*((A:R)*(x+y)+B)=0 := by
      change (A:R)*x^2+B*x=A*y^2+B*y at heq
      linear_combination heq
    obtain ⟨u,hu⟩ := hu
    rw [← hu] at hz
    exact sub_eq_zero.mp (by simpa using congrArg (· * (↑u⁻¹ : R)) hz)
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective hi (r:R)
  refine ⟨w.val,by positivity,by exact_mod_cast w.val_lt,?_⟩
  have ht := (ZMod.intCast_eq_intCast_iff (A*(w.val:ℤ)^2+B*w.val) r (3^e)).mp (by simpa [R,f] using hw)
  simpa using ht

private theorem map_oct {m x y : ℤ} (h : x ≡ y [ZMOD m]) : oct x ≡ oct y [ZMOD m] :=
  ((h.pow 2).mul_left 3).sub (h.mul_left 2)

private theorem low (r : ℤ) (b : ℕ) :
    ∃ v : ℤ, 0 ≤ v ∧ v < 2*3^b ∧ oct (10*v-3) + oct v ≡ r [ZMOD 2*3^b] := by
  let e := (r-1)%2
  have he : e=0 ∨ e=1 := by dsimp [e]; omega
  have hpar : 2 ∣ r-101*oct e-33 := by
    obtain he|he := he <;> rw [he] <;> norm_num [oct] <;> dsimp [e] at he <;> omega
  obtain ⟨t,ht⟩ := hpar
  obtain ⟨w,hw,hw',hwt⟩ := root3 606 (606*e-202) t b (fun z => ⟨202*z+202*e-67,-1,by ring⟩)
  refine ⟨2*w+e,by omega,by omega,?_⟩
  have hlow := (hwt.mul_left' (c:=2)).add_right (101*oct e+33)
  have hr : 2*t+(101*oct e+33)=r := by omega
  rw [← hr]
  convert hlow using 1
  unfold oct
  ring

/-- Short octagonal representatives for each residue modulo `2*3^a`. -/
theorem short_octagonal (r : ℤ) (a : ℕ) (ha : 8 ≤ a) :
    ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ 6*k < 2*3^a ∧ 6*l < 2*3^a ∧
      oct k + oct l ≡ r [ZMOD 2*3^a] := by
  let g := a/2
  let b := a-g
  let h : ℤ := 2*3^b
  let H : ℤ := 3^g
  have hg : 4 ≤ g := by dsimp [g];omega
  have hb : g ≤ b := by dsimp [g,b];omega
  have hsum : b+g=a := by dsimp [b,g];omega
  have hprod : h*H=2*3^a := by rw [←hsum,pow_add]; dsimp [h,H];ring
  have hdiv : H ∣ h := dvd_mul_of_dvd_right (pow_dvd_pow (3:ℤ) hb) 2
  have hH : 81 ≤ H := by
    change (3:ℤ)^4 ≤ 3^g
    exact pow_le_pow_right₀ (by decide) hg
  have hh : 0<h := by dsimp [h];positivity
  obtain ⟨v,hv,hv',hbase⟩ := low r b
  let u := (10*v-3)%h
  have hmu : u ≡ 10*v-3 [ZMOD h] := by simp [u,Int.ModEq]
  have hu := ((map_oct hmu).add_right (oct v)).trans hbase
  obtain ⟨t,ht⟩ := hu.dvd
  let D := 6*v-2
  obtain ⟨z,hz,hz',hzt⟩ := root3 0 D t g (fun _ => ⟨1-2*v,1,by dsimp [D];ring⟩)
  have hd : D*z ≡ t [ZMOD H] := by simpa [H] using hzt
  obtain ⟨i,j,hi,hj,hwi,hwj,hij⟩ := PolygonalLift.positive_digits 10 H 6 (by decide) (by decide) (by omega) z hz hz'
  have hsize {x i : ℤ} (hx : x < h) (hw : 6*(i+1) ≤ H) : 6*(x+h*i) < h*H := by
    calc 6*(x+h*i) < 6*(h+h*i) := by linarith
         _ = h*(6*(i+1)) := by ring
         _ ≤ h*H := by gcongr
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hh.ne'
  have hu' : u < h := Int.emod_lt_of_pos _ hh
  rw [←hprod]
  refine ⟨u+h*i,v+h*j,by positivity,by positivity,hsize hu' hwi,hsize hv' hwj,?_⟩
  obtain ⟨s,hs⟩ := hd.dvd
  obtain ⟨w,hw⟩ := hij.dvd
  obtain ⟨α,hα⟩ := hmu.dvd
  obtain ⟨γ,hγ⟩ := hdiv
  apply Int.modEq_iff_dvd.mpr
  refine ⟨s-D*w+6*γ*α*i-3*γ*(i^2+j^2),?_⟩
  have hDer : 6*u-2 = 10*D-6*h*α := by dsimp [D];linear_combination -6*hα
  have hR : r = oct u + oct v + h*t := by omega
  have hT : t = D*z+H*s := by omega
  have hZ : z = 10*i+j-H*w := by omega
  rw [hR,hT,hZ]
  unfold oct
  rw [hγ] at hDer ⊢
  dsimp [D] at hDer ⊢
  linear_combination -(H*γ)*i*hDer

end A374415
