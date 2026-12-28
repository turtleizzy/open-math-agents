import Dec28EBGridCosets
import Dec26UnitLift

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ}

theorem cube_root_power (np : p≠3) {a : ZMod p} (na : a≠0) (e : a^3=n) (k : ℕ) :
    ∃ z : ZMod (p^k), z^3=n ∧ IsUnit z ∧ ∀ b : ℤ, (b:ZMod p)≠a → IsUnit (z-b) := by
  obtain ⟨c,hc,hd⟩ := CubicPatch.cube_smooth hp.out np na e k
  have r := (ZMod.intCast_zmod_eq_zero_iff_dvd (c^3-n) (p^k)).mpr (by simpa using hd)
  refine ⟨c,sub_eq_zero.mp (by simpa using r),unit_cast k (hc ▸ na),?_⟩
  intro b j
  have v : ((c-b:ℤ):ZMod p)≠0 := by rw [Int.cast_sub,hc];exact sub_ne_zero.mpr (Ne.symm j)
  simpa using unit_cast k v

theorem split_pp {m : ℕ} (np : p≠3) (h : p-1=3*m) (hm : 0<m)
    (nc : ¬∃ t : ZMod p, t^3=n) (k : ℕ) :
    ∃ r s : ZMod (p^k), r^2+r+1=0 ∧ s^2+s+1=0 ∧ IsUnit (r-s) ∧ r+s= -1 ∧ r*s=1 := by
  have u : (n:ZMod p)≠0 := fun q => nc ⟨0,by simp [q]⟩
  have nu : (n:ZMod p)^m≠1 := fun q => nc (MAHall.cube_of_pow h hm q)
  have e : ((n:ZMod p)^m)^3=((1:ℤ):ZMod p) := by
    rw [←pow_mul,_root_.mul_comm,←h,ZMod.pow_card_sub_one_eq_one u,Int.cast_one]
  obtain ⟨r,w,_,j⟩ := cube_root_power np (pow_ne_zero m u) e k
  rw [Int.cast_one] at w
  have a : IsUnit (r-1) := by simpa using j 1 (by simpa using Ne.symm nu)
  have f : r^2+r+1=0 := by
    apply a.mul_left_cancel
    linear_combination w
  refine ⟨r,-1-r,f,by linear_combination f,?_,by ring,by linear_combination -f⟩
  have y : (r-(-1-r))*(r-(-1-r))= -3 := by linear_combination 4*f
  exact (IsUnit.mul_iff.mp (show IsUnit ((r-(-1-r))*(r-(-1-r))) by
    rw [y];exact (unit3 np k).neg)).1

#print axioms split_pp

end ThreeCubesResearch.FixedGrid
