import Dec29FXUnitaryIntegral

/-! Matrix identities for multiplication by a cubic element, its
adjugate, and an integral multiple of its relative quotient. -/

namespace ThreeCubesResearch.FX.Unitary

open NormGrid Matrix

variable {R : Type*} [CommRing R]
variable {w z x n b B e ε δ : R} {h d : Vec R}

theorem norm_adj (n : R) (a : Vec R) : N n (adj n a)=(N n a)^2 := by
  simp only [N,adj]
  ring

theorem mul_adj (n : R) (a : Vec R) :
    mul n (adj n a) a=⟨N n a,0,0⟩ := by
  apply Vec.ext <;> simp only [mul,N,adj] <;> ring

theorem norm_block (u : ε*δ=1) (l : ε*N n d=b) (r : δ*N n h=B) :
    N n (block n ε h d)=ε^2*B*b^2 := by
  rw [block,norm_sc,norm_mul,norm_adj,←l,←r]
  linear_combination -ε^3*N n h*(N n d)^2*u

theorem pair_block (l : ε*N n d=b) (r : δ*N n h=B) :
    mul n (block n δ d h) (block n ε h d) = ⟨b*B,0,0⟩ := by
  rw [block,block,mul_sc,NormGrid.mul_comm,mul_sc,
    mul_assoc n h,←mul_assoc n (adj n d),mul_adj]
  simp only [←l,←r]
  apply Vec.ext <;> simp only [sc,mul,adj,N] <;> ring

theorem clear_pair (s : w+z+1=0) (p : w*z=1)
    (l : ε*N n d=b) (r : δ*N n h=B) :
    (P z w x B b*C n (block n δ d h))ᵀ * J *
      (P w z x b B*C n (block n ε h d)) = ((b*B)^2) • J := by
  rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ←Matrix.mul_assoc (P z w x B b)ᵀ,←Matrix.mul_assoc ((P z w x B b)ᵀ*J),pair_P s p,Matrix.smul_mul,Matrix.mul_smul,
    ←Matrix.mul_assoc,pair_C,Matrix.mul_assoc,comp_C,pair_block l r]
  have c : C n ⟨b*B,0,0⟩ = (b*B) • (1 : Mat R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  rw [c,Matrix.mul_smul,Matrix.mul_one,smul_smul,sq]

theorem clear_det (u : ε*δ=1) (l : ε*N n d=b) (r : δ*N n h=B) :
    (P w z x b B*C n (block n ε h d)).det=(b*B)^3*ε^2 := by
  rw [det_mul,det_P,det_C,norm_block u l r]
  ring

theorem clear_conj (s : w+z+1=0) (p : w*z=1) (eq : x^3+e*b*B=n) (a : Vec R) :
    (P w z x b B*C n a)*X n=M w z x b B e*(P w z x b B*C n a) := by
  rw [Matrix.mul_assoc,comm_C,←Matrix.mul_assoc,conjugate s p eq,Matrix.mul_assoc]

#print axioms norm_block
#print axioms pair_block
#print axioms clear_pair
#print axioms clear_det
#print axioms clear_conj

end ThreeCubesResearch.FX.Unitary
