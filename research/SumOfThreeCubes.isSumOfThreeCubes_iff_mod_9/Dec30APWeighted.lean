import Dec30APAverage

/-! A single large prime rejects strictly more than two thirds of any finite positive weight. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

variable {f g : ℤ → ZMod 3} {x y : ℤ}

open Monitor
variable {U : Finset ℤ} {H R : ℕ}

variable {W : ℤ → ℝ}

theorem weighted (v : ∀ x ∈ U, Noncube x) (r : ∀ x ∈ U, 0< W x) (h : U.Nonempty)
    (B : ℕ) :
    ∃ p : ℕ, Strong B p ∧ (∀ x ∈ U, (x:ZMod p)≠0) ∧
      3*(∑ x ∈ U, if Local p x then W x else 0)<∑ x ∈ U, W x := by
  obtain ⟨f,m,l⟩ := average v r h
  obtain ⟨p,u,t⟩ := realize m (U:=U) (fun i => (v 0 i).ne rfl) B
  refine ⟨p,u,fun x i => (t x i).1,?_⟩
  have e : (∑ x ∈ U, if Local p x then W x else 0)=mass U W f := by
    apply sum_congr rfl
    intro x i
    by_cases e : f x=0 <;> simp [(t x i).2,e]
  rw [e]
  exact l

theorem third (v : ∀ x ∈ U, Noncube x) (h : U.Nonempty) (B : ℕ) :
    ∃ p : ℕ, Strong B p ∧ 3*(U.filter (fun x : ℤ => Local p x)).card< U.card := by
  obtain ⟨p,u,_,t⟩ := weighted (W:=fun _ => 1) v (fun _ _ => by norm_num) h B
  refine ⟨p,u,?_⟩
  rw [←sum_filter] at t
  simp only [sum_const,nsmul_eq_mul,mul_one] at t
  exact_mod_cast t

#print axioms weighted
#print axioms third
end

end ThreeCubesResearch.AP
