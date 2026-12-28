import Dec28EBGridNine
import Dec28EBGridRoots

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

private theorem axis {m x : ℤ} (h : ¬27∣m) (e : (m:ZMod 27)*x=0) : 3∣x := by
  by_contra u
  have n : (x:ZMod 3)≠0 := fun q => u ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp q)
  have w : IsUnit (x:ZMod 27) := unit_cast (p:=3) 3 n
  apply h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd m 27).mp
  apply w.mul_right_cancel
  rwa [zero_mul]

private theorem divided {x y z : ℤ} (h : 3∣x) (j : 3∣y)
    (e : (x:ZMod 243)^3+(y:ZMod 243)^3+(z:ZMod 243)^3=108) : False := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  have w : (243:ℤ)∣(3*a)^3+(3*b)^3+z^3-108 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 243).mp (by
      simp only [Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,e,sub_self])
  obtain ⟨q,f⟩ := w
  have c : 3∣z^3 := ⟨36+81*q-9*a^3-9*b^3,by linear_combination f⟩
  obtain ⟨d,rfl⟩ := Int.prime_three.dvd_of_dvd_pow c
  have r : (9:ℤ)∣a^3+b^3+d^3-4 := by
    refine ⟨q,?_⟩
    apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
    linear_combination f
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr r
  push_cast at g
  have bar : ∀ i j k : ZMod 9, i^3+j^3+k^3≠4 := by decide +kernel
  exact bar _ _ _ (sub_eq_zero.mp g)

theorem from108 {m : ℤ} (h : Local 108 m) (j : 3∣m) : 27∣m := by
  by_contra hn
  have ne : m≠0 := fun q => hn (by rw [q];exact dvd_zero _)
  obtain ⟨U,V,x,y,z,u,e⟩ := h.full ne 243 (by decide)
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨l,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  let f : ZMod 243 →+* ZMod 27 := ZMod.castHom (show 27∣243 by decide) _
  have t := u.map f
  simp only [map_intCast,show ((108:ℤ):ZMod 27)=0 by decide] at t
  have d : 9*(m:ZMod 27)=0 := by
    obtain ⟨a,rfl⟩ := j
    push_cast
    rw [←mul_assoc,show (9:ZMod 27)*3=0 by decide,zero_mul]
  obtain ⟨_,a,b⟩ := zero_lift t d
  exact divided (z:=k) (axis hn a) (axis hn b) (by simpa using e)

theorem optimal {m : ℤ} (h : Local 3 m) (j : Local 108 m) : 27∣m :=
  from108 j (divisible_three h)

#print axioms optimal

end ThreeCubesResearch.FixedGrid
