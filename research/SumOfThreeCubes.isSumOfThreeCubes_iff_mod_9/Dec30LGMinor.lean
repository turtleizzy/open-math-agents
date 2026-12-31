import Dec30LGLive
import Dec30SCritPigeon

/-! In a plane with an odd normal, a single minor tests lifting along the gradient at powers of two. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}

def Slice (N P₀ : Vec) (q₀ : ℤ) (U : Vec) : Prop :=
  SCrit.Ray P₀ q₀ U ∧ dot N U=0

theorem Slice.stable (N P₀ : Vec) (q₀ : ℤ) : SCrit.Stable (Slice N P₀ q₀) := by
  rintro X Y ⟨x,d⟩ ⟨y,e⟩ a
  refine ⟨SCrit.ray_stable _ _ _ _ x y a,?_⟩
  simp [dot] at d e ⊢
  linear_combination d+a*e

theorem odd_amplify (e : ¬(2:ℤ) ∣ a) (k : ℕ) (c : ℤ) :
    ∃ y : ℤ, (2:ℤ)^k ∣ c-y*a := by
  have u : IsCoprime (2:ℤ) a := ⟨(1-a)/2,1,by omega⟩
  obtain ⟨f,g,t⟩ := (show IsCoprime ((2:ℤ)^k) a from u.pow_left)
  exact ⟨c*g,c*f,by linear_combination -c*t⟩

theorem cross_minor (X G : Vec) (i j : Fin 3) (f : ∀ l, q₀ ∣ cross X G l) :
    q₀ ∣ X i*G j-X j*G i := by
  have a := f 0
  have b := f 1
  have c := f 2
  simp [cross] at a b c
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | assumption | rw [←neg_sub,dvd_neg];assumption

theorem cross_odd (o : HasOdd G) (e : ∀ l, (2:ℤ)^k ∣ cross V G l) :
    SCrit.Ray G ((2:ℤ)^k) V := by
  obtain ⟨i,m⟩ := o
  obtain ⟨a,v⟩ := odd_amplify m k (V i)
  apply SCrit.ray_iff.mpr
  refine ⟨a,fun j => Int.prime_two.pow_dvd_of_dvd_mul_left k m ?_⟩
  rw [show G i*(V j-a*G j)=(V j*G i-V i*G j)+G j*(V i-a*G i) by ring]
  exact dvd_add (cross_minor _ _ _ _ e) (dvd_mul_of_dvd_right v _)

theorem perp_cross (e : q₀ ∣ dot N X) (f : q₀ ∣ dot N G) (i : Fin 3) :
    q₀ ∣ cross (cross X G) N i := by
  rw [show cross (cross X G) N i=G i*dot N X-X i*dot N G by
    fin_cases i <;> simp [dot,cross] <;> ring]
  exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right f _)

theorem one_minor (o : HasOdd G) (v : ¬ (2:ℤ) ∣ N i)
    (e : (2:ℤ)^k ∣ dot N X) (f : (2:ℤ)^k ∣ dot N G)
    (g : (2:ℤ)^k ∣ cross X G i) : SCrit.Ray G ((2:ℤ)^k) X := by
  apply cross_odd o
  intro j
  apply Int.prime_two.pow_dvd_of_dvd_mul_left k v
  have h := cross_minor (cross X G) N j i (perp_cross e f)
  rw [mul_comm]
  exact (dvd_sub_left (dvd_mul_of_dvd_left g (N j))).mp h

theorem Slice.refine {R : Vec} (e : V=c • G+q₀ • R)
    (z : dot N V=0) (t : SCrit.Ray G d₀ R) :
    Slice N G (q₀*d₀) V := by
  obtain ⟨x,W,f⟩ := t
  refine ⟨⟨c+q₀*x,W,?_⟩,z⟩
  rw [e,f,smul_add,smul_smul,smul_smul,add_smul,add_assoc]

#print axioms one_minor
#print axioms Slice.refine

end
end ThreeCubesResearch.LG
