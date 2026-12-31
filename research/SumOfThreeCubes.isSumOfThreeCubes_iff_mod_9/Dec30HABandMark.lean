import Dec30HAPortCenter
import Dec29SwitchProject

/-! Linear readings at a tangent pole. A single integer mark records the congruence needed to lift the reading. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}


structure Mark (n D : ℤ) (A U : Vec) (l : Fin 3) (Q : ℕ) (x y z : ℤ) : Prop where
  level : cube A = n*D^3
  top : ((Q*Q:ℕ):ℤ) ∣ cube U-n
  tangent : ((Q*Q:ℕ):ℤ) ∣ polar (offset D A U) A
  unit : IsCoprime ((Q*Q:ℕ):ℤ) (A l)
  supported : ∃ k : ℕ, ((Q*Q:ℕ):ℤ) ∣ D^k
  aligned : Aligned A U l (Q*Q) x y
  nonzero : x≠0 ∨ y≠0
  left : |x| ≤ (Q:ℤ)
  right : |y| ≤ (Q:ℤ)
  lift : ∀ V, ((Q*Q:ℕ):ℤ) ∣ 3*polar V U →
    ((Q*Q:ℕ):ℤ) ∣ 3*(z*polar V A + Block.coeff A l*reading l x y V)

theorem mark (eq : cube A=n*D^3) (p : 0 < Q)
    (top : ((Q*Q:ℕ):ℤ) ∣ cube U-n)
    (a : ((Q*Q:ℕ):ℤ) ∣ polar (offset D A U) A)
    (u : IsCoprime ((Q*Q:ℕ):ℤ) (A l))
    (d : ((Q*Q:ℕ):ℤ) ∣ D^k) :
    ∃ x y z, Mark n D A U l Q x y z := by
  let W := offset D A U
  let B := ((Q*Q:ℕ):ℤ)
  have bp : 0 < B := by unfold B;positivity
  obtain ⟨x,y,e,r,s,h⟩ := Axes.pigeon Q p (component A U l (l+1)) (component A U l (l+2))
  have g : Aligned A U l (Q*Q) x y := h
  obtain ⟨b,v⟩ := Switch.dual bp (fun _ w => skew_cancel eq top a u d w)
  let z := b*reading l x y W*U l^2
  refine ⟨x,y,z,eq,top,a,u,⟨k,d⟩,g,e,r,s,?_⟩
  intro V y'
  obtain ⟨c,ac⟩ := g.cross V W
  obtain ⟨d',ad⟩ := v
  obtain ⟨t,at'⟩ := y'
  refine ⟨3*b*c+3*d'*reading l x y V + b*reading l x y W*A l^2*t,?_⟩
  unfold z
  change Block.coeff A l-b*skew A U l W=((Q*Q:ℕ):ℤ)*d' at ad
  unfold skew at ac ad
  linear_combination 3*b*ac+3*reading l x y V*ad+b*reading l x y W*A l^2*at'

theorem Mark.cancel (m : Mark n D A U l Q x y z)
    (e : ((Q*Q:ℕ):ℤ) ∣ w*reading l x y (offset D A U)) :
    ∃ j : ℤ, j ≠ 0 ∧ |j| ≤ (Q:ℤ) ∧ ((Q*Q:ℕ):ℤ) ∣ w*j*Block.coeff A l := by
  obtain ⟨k,d⟩ := m.supported
  have step (j a : ℤ) (v : ((Q*Q:ℕ):ℤ) ∣ j*skew A U l (offset D A U) -
      a*reading l x y (offset D A U)) :
      ((Q*Q:ℕ):ℤ) ∣ w*j*Block.coeff A l := by
    apply skew_cancel m.level m.top m.tangent m.unit d
    rw [show w*j*skew A U l (offset D A U) =
      w*(j*skew A U l (offset D A U)-a*reading l x y (offset D A U)) +
      a*(w*reading l x y (offset D A U)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right e _)
  rcases m.nonzero with b|b
  · exact ⟨x,b,m.left,step x _ (m.aligned.both _).1⟩
  exact ⟨y,b,m.right,step y _ (m.aligned.both _).2⟩

#print axioms mark
#print axioms Mark.cancel


end Band

end
end ThreeCubesResearch.HA
