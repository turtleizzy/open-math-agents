import Dec29SwitchAffine
import Dec29FXMeshFamily
import Dec29ICNCenterDen

/-! Reducing the common denominator and using all eleven distinct index evaluations. -/
namespace ThreeCubesResearch.Switch

open Stride ICN.Center

variable {D B a b X Y u v : ℤ}

theorem cancel_data (p : 0< D) (s : B∣X-D*a) (t : B∣Y-D*b) :
    ∃ d e m n f g : ℤ, 0< d ∧ 0< e ∧ IsCoprime e (f*m+g*n) ∧
      D=d*e ∧ X=d*(e*a+B*m) ∧ Y=d*(e*b+B*n) := by
  obtain ⟨x,hx⟩ := s
  obtain ⟨y,hy⟩ := t
  let V : Vec := ![x,y,D]
  have k : V≠0 := fun eq => p.ne' (congrFun eq 2)
  obtain ⟨d,Z,U,dp,h,c⟩ := MeshSharp.primitive k
  have a₁ : x=d*Z 0 := congrFun h 0
  have a₂ : y=d*Z 1 := congrFun h 1
  have a₃ : D=d*Z 2 := congrFun h 2
  have z : 0< Z 2 := pos_of_mul_pos_right (a₃ ▸ p) dp.le
  refine ⟨d,Z 2,Z 0,Z 1,U 0,U 1,dp,z,⟨U 2,1,?_⟩,a₃,?_,?_⟩
  · unfold dot at c;linear_combination c
  · linear_combination hx+a*a₃+B*a₁
  · linear_combination hy+b*a₃+B*a₂

theorem cancel_point {j G z S T : ℤ} (bp : 0< B)
    (c : B∣z-G*(S+T*j)) (h : D*z=G*(D*S+B*a+(D*T+B*b)*j)) :
    D∣G*(a+b*j) := by
  obtain ⟨m,w⟩ := c
  refine ⟨m,mul_left_cancel₀ bp.ne' ?_⟩
  linear_combination D*w-h

namespace Bundle

variable {S T J V W R U L : ℤ} (r : Bundle B S T J V W R U)

theorem parameters (p : 0< B) (fit : 6*J*V^2*W< B) (l : 0< L)
    (steps : ∀ i j : ℕ, i< j → j≤10 → r.j j-r.j i∣L) :
    ∃ D a b : ℤ, 0< D ∧ D^10 ≤ U^11*L^10 ∧
      ∀ i≤10, D*r.z i=r.d*r.g i*(D*S+B*a+(D*T+B*b)*r.j i) := by
  obtain ⟨d,e,m,n,f,g,dp,ep,co,de,x,y⟩ := cancel_data r.pos r.residue.1 r.residue.2
  have eq (i : ℕ) (h : i≤10) :
      e*r.z i=r.d*r.g i*(e*S+B*m+(e*T+B*n)*r.j i) := by
    have w := r.affine fit h
    rw [de,x,y] at w
    apply mul_left_cancel₀ dp.ne'
    linear_combination w
  refine ⟨e,m,n,ep,?_,eq⟩
  apply denom_bound (g:=fun i => r.d*r.g i) ep l co 10 steps
  · exact fun i h => cancel_point p (r.hit i h) (eq i h)
  exact fun i h => ⟨mul_pos r.dp (r.two i h).1,r.high i h⟩

#print axioms parameters
end Bundle

end ThreeCubesResearch.Switch
