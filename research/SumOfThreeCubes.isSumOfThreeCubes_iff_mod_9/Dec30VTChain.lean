import Dec30VTCurve

/-! Two successive integral parameters, using a different coordinate at the second step. -/
namespace ThreeCubesResearch.VT.Curve

open NX.Toric

set_option maxHeartbeats 2300000

variable {w a b c d x y z s e r f g u v : ℤ}

structure Target (w x y z : ℤ) : Prop where
  sum : x+y+z=3*w
  prim : Primitive x y z
  left : Cube x
  mid : Cube y
  right : Cube z

def Chain (w a b c : ℤ) := ∃ f g u v : ℤ, a*f*g+b*f^2+c*g^2=3*w ∧
  Target w (a*f*g*u^2) (b*f^2*u*v) (c*g^2*v^2)

theorem pair (h : Primitive x y z) (i : s∣x) (j : s∣z^2) : IsCoprime s y := by
  obtain ⟨l,m,n,t⟩ := h
  obtain ⟨a,p⟩ := i
  obtain ⟨b,q⟩ := j
  exact ⟨l*a*(l*x+2*(m*y+n*z))+n^2*b,m*(m*y+2*n*z),by
    linear_combination (l*x+m*y+n*z+1)*t-l*(l*x+2*(m*y+n*z))*p-n^2*q⟩

theorem split (h : Primitive x y z) (q : Cube x)
    (t : x=a*b*r^3) (i : a∣z^2) (j : b∣y^2) (l : r≠0) : Cube a := by
  have k := pair h (show a∣x by rw [t];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) i
  have e : IsCoprime a b := k.pow_right.of_isCoprime_of_dvd_right j
  obtain ⟨m,o⟩ := q
  obtain ⟨v,n⟩ := exact_root (t.symm.trans o) l
  exact (Int.eq_pow_of_mul_eq_pow_odd e (by decide) n).1

theorem extract (h : Target w (a*f*g*u^2) (b*f^2*u*v) (c*g^2*v^2))
    (t : a=s*e*r^3) (i : s∣c^2) (j : e∣b^2) (l : r≠0) : Cube (s*g) := by
  apply split (a:=s*g) (b:=e*f*u^2) h.prim h.left _ _ _ l
  · rw [t];ring
  · obtain ⟨x,i⟩ := i
    exact ⟨x*g^3*v^4,by linear_combination g^4*v^4*i⟩
  obtain ⟨x,j⟩ := j
  exact ⟨x*f^3*v^2,by linear_combination f^4*u^2*v^2*j⟩

theorem cube_res (h : Cube x) : x%9=0 ∨ x%9=1 ∨ x%9=8 := by
  obtain ⟨a,rfl⟩ := h
  rcases show a=3*(a/3) ∨ a=3*(a/3)+1 ∨ a=3*(a/3)+2 by omega with i|i|i <;>
    rw [i] <;> ring_nf <;> omega

theorem Target.unit (p : Target w x y z) (h : w%9=4) : x%9=1 ∧ y%9=1 ∧ z%9=1 := by
  have a := p.sum
  have i := cube_res p.left
  have j := cube_res p.mid
  have k := cube_res p.right
  omega

theorem Target.product (p : Target w x y z) (h : w%9=4) (l : x*y*z=d^3) : d%9=4 := by
  obtain ⟨i,j,k⟩ := p.unit h
  have r := p.sum
  have m : d^3%27=10 := by
    have q : 27∣x*y*z-(x+y+z-2) := by
      rw [show x=9*(x/9)+1 by omega,show y=9*(y/9)+1 by omega,show z=9*(z/9)+1 by omega]
      ring_nf
      omega
    omega
  have t : (d:ZMod 27)^3=10 := by
    rw [←Int.cast_pow]
    exact (show ((d^3:ℤ):ZMod 27)=((10:ℤ):ZMod 27) from
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr m).trans (by norm_num)
  have q : ∀ i : ZMod 27, i^3=10 → 3*i=12 := by decide +kernel
  have z : 3*d≡12 [ZMOD 27] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast;exact q d t)
  unfold Int.ModEq at z
  omega

#print axioms extract
#print axioms Target.product

end ThreeCubesResearch.VT.Curve
