import Dec28XSTriDigits
import Dec27GESeparatedWild

/-! A prescribed ternary quotient mod nine with a balanced integer lift. -/
namespace ThreeCubesResearch.XS.Tri

open Polynomial

theorem cube_error {v w : ℤ_[3]} {j k : ℕ} (le : k<j)
    (hv : (3:ℤ_[3])^j∣v-w) (hw : (3:ℤ_[3])^k∣w) :
    (3:ℤ_[3])^(j+(2*k+1))∣v^3-w^3 := by
  obtain ⟨a,rfl⟩ := hw
  obtain ⟨s,hs⟩ := hv
  have e : v=3^k*a+3^j*s := by linear_combination hs
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1≤j from le)
  refine ⟨a^2*s+3*a*3^d*s^2+3*(3^d)^2*s^3,?_⟩
  rw [e,pow_add,pow_succ _ (2*k), Nat.mul_comm 2 k,pow_mul,hd,pow_add _ _ d,pow_succ _ k]
  ring

theorem unit_three {m c : ℤ} (hc : c=1 ∨ c= -1) (root : 9∣m-c) :
    ∃ t : ℤ_[3], t^3=m := by
  obtain ⟨t,ht⟩ := Dec27GE.Separated.cube_three (by omega) root
  rcases hc with rfl|rfl
  · exact ⟨t,by simpa using ht⟩
  · exact ⟨-t,by rw [show (-t)^3= -(t^3) by ring]; simpa using ht⟩

theorem square_three {b m : ℤ} (unit : b=1 ∨ b= -1) (root : 9∣m-2*b) :
    ∃ t : ℤ_[3], 2*(b:ℤ_[3])*t^2=m := by
  let f : ℤ[X] := C (2*b)*X^2-C m
  have e : f.eval 1=2*b-m := by simp [f]
  have d : f.derivative.eval 1=4*b := by
    simp [f,derivative_mul,derivative_pow]
    ring
  obtain ⟨t,ht,_⟩ := PairSumFibers.hensel_simple (p:=3) f 1
    (by rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num; omega)
    (by rw [d,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num; omega)
  refine ⟨t,sub_eq_zero.mp ?_⟩
  simpa [f,map_ofNat] using ht

theorem prescribed {n c : ℤ} (u : ℤ) {k : ℕ} (hc : c=1 ∨ c= -1)
    (root : 9∣n-c) (hk : 2≤k) :
    ∃ a v : ℤ, 2*|a|<3^(k+1) ∧ n=a^3+3^k*v ∧ 9∣v-u := by
  have d : (9:ℤ)∣(3:ℤ)^k*u :=
    dvd_mul_of_dvd_left (pow_dvd_pow (3:ℤ) hk) _
  obtain ⟨t,ht⟩ := unit_three (m:=n-3^k*u) hc (by omega)
  let a := (digits t).val (k+1)
  have e := cube_error (v:=(a:ℤ_[3])) (w:=t) (j:=k+1) (k:=0)
    (by omega) (by simpa only [a,neg_sub] using dvd_neg.mpr (digits_error t (k+1)))
    (by simp)
  rw [ht,show k+1+(2*0+1)=k+2 by omega] at e
  have p : (3:ℤ)^(k+2)∣a^3-(n-3^k*u) := cast_dvd.mp (by push_cast at *; exact e)
  obtain ⟨q,hq⟩ := p
  rw [pow_add] at hq
  exact ⟨a,u-9*q,(digits t).centered _,by linear_combination -hq,by omega⟩

#print axioms cube_error
#print axioms square_three
#print axioms prescribed
end ThreeCubesResearch.XS.Tri
