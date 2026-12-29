import Dec29RadixInverse

/-! The integral tangent plane at a primitive rational point gives a coherent lift with twice the precision. -/
namespace ThreeCubesResearch.Radix

variable {q : ℕ} {n A B C D : ℤ}

def Track (D A : ℤ) (x : Digits q) : Prop := ∀ j : ℕ, (q:ℤ)^j ∣ D*x.val j-A

def Strong (x y z : Digits q) (n : ℤ) : Prop :=
  ∀ j : ℕ, (q:ℤ)^(j+j) ∣ x.val j^3+y.val j^3+z.val j^3-n

theorem Strong.accurate {x y z : Digits q} (h : Strong x y z n) : Accurate x y z n := by
  intro r
  exact ⟨r,fun j hj => (pow_dvd_pow _ (Nat.add_le_add_left hj _)).trans (h j)⟩

theorem basepoint (onC : A^3+B^3+C^3=n*D^3) (ca : IsCoprime D A) :
    ∃ U V W : ℤ, A^2*U+B^2*V+C^2*W=n*D^2 := by
  obtain ⟨k,t,eq⟩ := (show IsCoprime D (A^2) from ca.pow_right)
  exact ⟨k*A+t*n*D^2,k*B,k*C,by linear_combination k*onC+n*D^2*eq⟩

theorem double_mod (cop : IsCoprime D (q:ℤ)) (onC : A^3+B^3+C^3=n*D^3)
    (j : ℕ) (x y z : ℤ) (hg : A^2*x+B^2*y+C^2*z=n*D^2)
    (hx : (q:ℤ)^j ∣ D*x-A) (hy : (q:ℤ)^j ∣ D*y-B) (hz : (q:ℤ)^j ∣ D*z-C) :
    (q:ℤ)^(j+j) ∣ x^3+y^3+z^3-n := by
  apply (show IsCoprime ((q:ℤ)^(j+j)) (D^3) from cop.symm.pow_left.pow_right).dvd_of_dvd_mul_left
  rw [show D^3*(x^3+y^3+z^3-n) =
    (D*x-A)^2*(D*x+2*A)+(D*y-B)^2*(D*y+2*B)+(D*z-C)^2*(D*z+2*C) by
      linear_combination 3*D*hg-2*onC, pow_add,←pow_two]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy _) _)) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hz _) _)

theorem lift (hq : 0 < q) (cop : IsCoprime D (q:ℤ)) (onC : A^3+B^3+C^3=n*D^3)
    (ca : IsCoprime D A) :
    ∃ x y z : Digits q, Strong x y z n ∧ Track D A x ∧ Track D B y ∧ Track D C z := by
  obtain ⟨U,V,W,e⟩ := basepoint onC ca
  obtain ⟨t,ht⟩ := inverse hq cop
  have h (a u : ℤ) : Track D a (through t u (a-D*u)) := fun j => through_num _ _ _ _ _ (ht j)
  refine ⟨_,_,_,?_,h A U,h B V,h C W⟩
  intro j
  refine double_mod cop onC j _ _ _ ?_ (h A U j) (h B V j) (h C W j)
  simp only [through]
  linear_combination (1-D*t.val j)*e+t.val j*onC

#print axioms Strong.accurate
#print axioms basepoint
#print axioms double_mod
#print axioms lift

end ThreeCubesResearch.Radix
