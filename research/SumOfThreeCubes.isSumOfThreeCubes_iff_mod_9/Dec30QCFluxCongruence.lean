import Dec30QCFluxBound

/-! Every integral linear combination divisible by the total has a quotient of polynomial height. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

variable {A B D : ℚ}

theorem total_bound (hT : 24 ≤ (T:ℚ)) (hn : x^3+y^3+z^3=n)
    (ht : x+y+z=t) (h₀ : t≠0) (hx : x∈ZQ) (hy : y∈ZQ) (hz : z∈ZQ)
    (hnb : |n| ≤ T) (hnc : ∀ w : ℚ, w^3≠n)
    (ha : 4*|A| ≤ T) (hb : 4*|B| ≤ T) (hd : 4*|D| ≤ T)
    (ia : A∈ZQ) (ib : B∈ZQ) (id : D∈ZQ) (ik : K∈ZQ)
    (he : A*x+B*y+D*z=K*t) :
    |K| ≤ (T:ℚ)^20000000001 := by
  have hi : t∈ZQ := ht ▸ ZQ.add_mem (ZQ.add_mem hx hy) hz
  rcases pair_small hT (int_abs hi h₀) ht hn hnb with hs|hs|hs
  · exact local_bound hT hn ht h₀ hi hy hz hnb hnc ha hb hd ia ib id ik he hs
  · exact local_bound (x:=y) hT (by rw [← hn]; ring) (by rw [← ht]; ring)
      h₀ hi hz hx hnb hnc hb hd ha ib id ia ik (by linear_combination he) hs
  exact local_bound (x:=z) hT (by rw [← hn]; ring) (by rw [← ht]; ring)
    h₀ hi hx hy hnb hnc hd ha hb id ia ib ik (by linear_combination he) hs

theorem quotient {x y z A B D n K : ℤ} (hT : 24 ≤ T)
    (hn : x^3+y^3+z^3=n) (ht : x+y+z≠0)
    (hnb : |n| ≤ (T:ℤ)) (hnc : ∀ w : ℚ, w^3≠n)
    (ha : 4*|A| ≤ (T:ℤ)) (hb : 4*|B| ≤ (T:ℤ)) (hd : 4*|D| ≤ (T:ℤ))
    (he : A*x+B*y+D*z=K*(x+y+z)) :
    |K| ≤ (T:ℤ)^20000000001 := by
  have h := total_bound (T:=T) (n:=n) (t:=(x:ℚ)+y+z) (by exact_mod_cast hT)
    (by exact_mod_cast hn) rfl (by exact_mod_cast ht)
    (int_mem x) (int_mem y) (int_mem z) (by exact_mod_cast hnb) hnc
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hd)
    (int_mem A) (int_mem B) (int_mem D) (int_mem K) (by exact_mod_cast he)
  exact_mod_cast h

#print axioms total_bound
#print axioms quotient


end
end Flux

end ThreeCubesResearch.QC
