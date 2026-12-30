import Dec30FormTest
import Dec30FormSextic

/-! Construction with seven free integer entries and a chosen target. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 2200000

def tensor (n a b c p q r s : ℤ) : I → M ℤ :=
  ![!![n,1,0;1,a,b;0,b,c],!![1,a,b;a,p,q;b,q,r],!![0,b,c;b,q,r;c,r,s]]

theorem tensor_symm (n a b c p q r s : ℤ) : Symmetric (tensor n a b c p q r s) := by
  constructor <;> intro i j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem tensor_det (n a b c p q r s : ℤ) :
    (tensor n a b c p q r s 0).det = pivot n a b c p q r s := by
  simp [tensor,det_fin_three,pivot]
  ring

theorem tensor_quartic (n a b c p q r s : ℤ) :
    quartic (tensor n a b c p q r s) = K n a b c p q r s := by
  simp [quartic,sand,piece,tensor,adjugate_fin_three,K]
  ring

theorem tensor_disc (n a b c p q r s : ℤ) :
    discT (tensor n a b c p q r s) = D n a b c p q r s := by
  unfold discT D
  congr 1 <;> simp [piece,tensor,adjugate_fin_three,J₀,J₁,J₂,J₃] <;> ring

theorem integral {n a b c p q r s : ℤ}
    (ht : pivot n a b c p q r s≠0) (hk : K n a b c p q r s=0) (hs : S n a b c p q r s=1) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  apply solve (tensor_symm n a b c p q r s)
  · rwa [tensor_det]
  · rwa [tensor_quartic]
  · rw [tensor_disc,tensor_det,disc_of_K hk,hs,mul_one]

theorem interval {n a b c p q r s : ℤ} (hk : K n a b c p q r s=0)
    (hd : 0< D n a b c p q r s) (hu : D n a b c p q r s<2*pivot n a b c p q r s^2) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  rw [disc_of_K hk] at hd hu
  have ht : 0< pivot n a b c p q r s^2 := by linarith
  apply integral (by exact fun h => by rw [h] at ht;norm_num at ht) hk
  have h1 := pos_of_mul_pos_right hd ht.le
  have h2 := lt_of_mul_lt_mul_left (hu.trans_eq (mul_comm _ _)) ht.le
  omega

#print axioms integral
#print axioms interval

end ThreeCubesResearch.Form
