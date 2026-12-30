import Dec30RNSlab

/-! Removing the common factor in a solvable linear test by a Bézout relation. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

theorem factor (q : ℕ) (x y : ℤ) :
    ∃ g : ℕ, g ∣ q ∧ (g:ℤ) ∣ x ∧ (g:ℤ) ∣ y ∧
      ∃ u r s : ℤ, (g:ℤ) = (q:ℤ)*u + x*r + y*s := by
  let h := x.gcd y
  let g := (q:ℤ).gcd h
  have m : (g:ℤ) ∣ (h:ℤ) := Int.gcd_dvd_right _ _
  refine ⟨g,Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _),
    dvd_trans m (Int.gcd_dvd_left _ _),dvd_trans m (Int.gcd_dvd_right _ _),
    (q:ℤ).gcdA h, x.gcdA y * (q:ℤ).gcdB h,x.gcdB y * (q:ℤ).gcdB h,?_⟩
  have j : (g:ℤ) = (q:ℤ)*(q:ℤ).gcdA h+(h:ℤ)*(q:ℤ).gcdB h :=
    Int.gcd_eq_gcd_ab _ _
  have k : (h:ℤ) = x*x.gcdA y+y*x.gcdB y := Int.gcd_eq_gcd_ab _ _
  linear_combination j + (q:ℤ).gcdB h * k

theorem extract (hq : 0 < q) {x y z : ℤ}
    (e : (q:ℤ) ∣ x*a+y*b+z) :
    ∃ g : ℕ, g ∣ q ∧ ∃ v : Trip ℤ, x=g*v.1 ∧ y=g*v.2.1 ∧ z=g*v.2.2 ∧
    prim (q/g) v ∧ (↑(q/g):ℤ) ∣ v.1*a+v.2.1*b+v.2.2 := by
  obtain ⟨g,gq,gx,gy,u,r,s,h⟩ := factor q x y
  have gp := Nat.pos_of_dvd_of_pos gq hq
  have gn : (g:ℤ) ≠ 0 := by positivity
  have gz : (g:ℤ) ∣ z := (dvd_add_right
    (dvd_add (dvd_mul_of_dvd_left gx a) (dvd_mul_of_dvd_left gy b))).mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr gq) e)
  obtain ⟨l,rfl⟩ := gx
  obtain ⟨m,rfl⟩ := gy
  obtain ⟨n,rfl⟩ := gz
  have t : (g:ℤ)*(↑(q/g):ℤ) = q := by exact_mod_cast Nat.mul_div_cancel' gq
  refine ⟨g,gq,(l,m,n),rfl,rfl,rfl,⟨r,s,?_⟩,?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨u,mul_left_cancel₀ gn ?_⟩
    simp only
    linear_combination h - u*t
  apply (Int.mul_dvd_mul_iff_left gn).mp
  rw [t]
  simp only
  convert e using 1
  ring

#print axioms extract

end
end ThreeCubesResearch.RN
