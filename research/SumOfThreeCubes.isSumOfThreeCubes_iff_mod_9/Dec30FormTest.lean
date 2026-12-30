import Dec30FormBlocks

/-! A quartic equation and a discriminant equation suffice for integral diagonalization. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 800000

def sand (T : I → M ℤ) (i j : I) := T i * piece T j
def quartic (T : I → M ℤ) := sand T 1 2 1 2 - sand T 2 1 1 2

private theorem turn {T : I → M ℤ} (hs : Symmetric T) (i j k l : I) :
    sand T i j k l = sand T j i l k := by
  have h (a : I) : (T a)ᵀ = T a := by
    ext m n
    exact hs.symm a n m
  have ht : (sand T i j)ᵀ=sand T j i := by
    simp only [sand,piece,Matrix.transpose_mul,Matrix.adjugate_transpose,h,mul_assoc]
  exact congrArg (fun m : M ℤ => m l k) ht

private theorem edge {T : I → M ℤ} (hs : Symmetric T) (i j k : I) :
    sand T i j k 0 = sand T j i k 0 := by
  have ht : T i k j=T j k i := by
    rw [hs.swap i k j,hs.symm k i j,hs.swap k j i]
  simp [sand,Matrix.mul_apply,first_col hs,ht]

theorem sand_eq {T : I → M ℤ} (hs : Symmetric T) (hk : quartic T=0) :
    sand T 1 2 = sand T 2 1 := by
  have h1 : sand T 1 2 1 2 = sand T 2 1 1 2 := sub_eq_zero.mp hk
  have h2 (i : I) : sand T 1 2 0 i = sand T 2 1 0 i := by
    rw [turn hs 1 2 0 i,turn hs 2 1 0 i,edge hs]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h2 0
  · exact h2 1
  · exact h2 2
  · exact edge hs 1 2 1
  · exact turn hs 1 2 1 1
  · exact h1
  · exact edge hs 1 2 2
  · exact (turn hs 1 2 2 1).trans (h1.symm.trans (turn hs 1 2 1 2))
  · exact turn hs 1 2 2 2

theorem commute_of_quartic {T : I → M ℤ} (hs : Symmetric T) (hk : quartic T=0) :
    Commute (piece T 1) (piece T 2) := by
  have h := congrArg ((T 0).adjugate * ·) (sand_eq hs hk)
  simpa only [sand,piece,mul_assoc,Commute,SemiconjBy] using h

theorem volume {T : I → M ℤ} (hs : Symmetric T) (ht : (T 0).det≠0)
    (hk : quartic T=0) (hd : discT T=(T 0).det^2) :
    ∃ L : M ℝ, |L.det| =1 ∧ ∀ v : V ℤ,
      prod3 (L *ᵥ lift v)=((combine T v).det:ℝ) := by
  exact integer_matrix ht hd (factored hs (commute_of_quartic hs hk))

theorem solve {T : I → M ℤ} (hs : Symmetric T) (ht : (T 0).det≠0)
    (hk : quartic T=0) (hd : discT T=(T 0).det^2) :
    ∃ x y z : ℤ, x^3+y^3+z^3=T 0 0 0 := by
  obtain ⟨L,hl,hp⟩ := volume hs ht hk hd
  exact first_entry hs L hl hp

#print axioms solve

end ThreeCubesResearch.Form
