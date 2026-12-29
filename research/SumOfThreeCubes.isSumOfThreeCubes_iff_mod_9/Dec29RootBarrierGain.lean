import Dec29RootBarrierWindow

/-! An explicit loss at one small multiple in one of the three ranges. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {E B H K L J : ℕ}

theorem gain (s : Scales D A E B H K L) (f : Fixed n D A E T)
    (height : budget A D E*(B:ℤ)^5 < (2:ℤ)^J) :
    ∃ g S r : ℕ, range E B H K g S ∧ 0< r ∧ r≤1+3*E*J ∧
      (↑(g*B:ℕ):ℤ)*g*S ≤ 18*cost A E*sz (T (g*B*r)) := by
  obtain ⟨g,S,e,v,u,ne,bd⟩ := three s f
  obtain ⟨p,up,k,w⟩ := limits s e
  have b := s.bp
  have q := f.pos
  have c := cost_pos A E
  have l : 0< g*B := by positivity
  by_cases a : sz (T (g*B))≤(↑(g*B:ℕ):ℤ)^2
  · have bound := (within b (Nat.mul_le_mul_right B up) k bd a).trans_lt height
    let z := 1+2*E*J
    have ap (i : ℕ) (_ : i≤ J) : anchored D A T (z+i*E) := by
      rw [show z+i*E=1+E*(2*J+i) by unfold z;ring]
      exact f.close _
    obtain ⟨r,h,o,d⟩ := multiple f.row l u (a:=z) (by unfold z;omega) q
      (by unfold z;omega) ap ne bound
    refine ⟨g,S,r,e,h,o.trans_eq (by unfold z;ring),?_⟩
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ)< B)
    rw [Nat.cast_mul] at d ⊢
    linarith [mul_le_mul_of_nonneg_right bd (sz_nonneg (T (g*B*r))),
      mul_le_mul_of_nonneg_left d (by positivity : (0:ℤ)≤ S)]
  · refine ⟨g,S,1,e,by decide,by omega,?_⟩
    rw [mul_one]
    have y : (↑(g*B:ℕ):ℤ)*(g:ℤ)*S≤(↑(g*B:ℕ):ℤ)^2 := by
      rw [sq,Nat.cast_mul,←mul_assoc ((g:ℤ)*B)]
      gcongr
    have z : 1≤18*cost A E := by omega
    exact y.trans ((le_of_not_ge a).trans (le_mul_of_one_le_left (sz_nonneg _) z))

#print axioms gain

end ThreeCubesResearch.RootBarrier
