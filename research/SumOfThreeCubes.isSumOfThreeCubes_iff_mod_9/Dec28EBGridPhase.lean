import Dec28EBGridScale

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

def phase (R : Type*) [CommRing R] : Vec (E R) := ⟨put 3,0,⟨2,1⟩⟩
def ram (k : R) : Vec R := ⟨1,k,1⟩

theorem phase_norm (k : R) :
    N (put (3*k)) (phase R)=⟨27*(1+k^2),27*(2*k^2)⟩ := by
  simp only [phase,N,zero_pow (by decide : (3:ℕ)≠0),mul_zero,zero_mul,add_zero,sub_zero]
  apply QuadraticAlgebra.ext <;>
    simp only [put,pow_succ,pow_zero,one_mul,re_mul,im_mul,re_add,im_add] <;> ring

theorem phase_factor (k : R) :
    factor (3*k) (phase R)=sc 9 (ram k) := by
  apply Vec.ext <;>
    simp only [factor,ram,phase,put,sc,norm_eq,pol,re_zero,im_zero] <;> ring

theorem phase_lift {k z s : R} (hs : s=1 ∨ s= -1)
    (e : (s*(1+k^2))^3+(s*(2*k^2))^3+z^3=3*k)
    (h : IsUnit (1+3*k^4)) :
    Full (3*k) 27 := by
  have q : Q (s*(1+k^2)) (s*(2*k^2))=1+3*k^4 := by
    unfold Q
    rcases hs with rfl|rfl <;> ring
  have w : N (3*k) (ram k)=Q (s*(1+k^2)) (s*(2*k^2)) := by
    rw [q]
    unfold N ram
    ring
  obtain ⟨U,row,bl⟩ := divide_row w (q.symm ▸ h) e
  refine ⟨sc 3 U,sc (put s) (phase R),_,_,_,⟨?_,?_,?_⟩,e⟩
  · rw [factor_sc,phase_factor k,double_sc,mul_scaled,row]
    rw [show 3*(s^2*9)=(27:R) by rcases hs with rfl|rfl <;> ring]
  · rw [norm_sc,phase_norm k]
    apply QuadraticAlgebra.ext <;> simp only [put,pow_succ,pow_zero,one_mul,re_mul,im_mul] <;>
      rcases hs with rfl|rfl <;> ring
  rw [norm_sc,bl]
  ring

theorem one_lift {n z : R} (e : z^3=n+243) : Full n 27 := by
  let B : Vec (E R) := ⟨⟨3,-3⟩,0,0⟩
  refine ⟨thetaSub z,B,-3,-6,z,⟨?_,?_,?_⟩,?_⟩
  · apply Vec.ext <;> simp only [B,mul,thetaSub,sc,factor,norm_eq,pol,re_zero,im_zero] <;> ring
  · simp only [B,N,zero_pow (by decide : (3:ℕ)≠0),mul_zero,add_zero,sub_zero]
    apply QuadraticAlgebra.ext <;>
      simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul] <;> ring
  · rw [norm_theta,e]
    ring
  rw [e]
  ring

#print axioms phase_lift
#print axioms one_lift

end ThreeCubesResearch.FixedGrid
