import SplitPrimeFourier
import SplitPrimeMassBounds
import SmoothPrimeCancellationBridge

/-! Extract the point counts and the finite-field bound from the cubic
relation among the three nonzero-frequency values. -/
namespace ThreeCubesResearch.SplitPrimeFourierCounts
open ZMod SplitPrimeFourier SmoothPrimeCancellation

theorem formula {p : ℕ} [Fact p.Prime] (d : ℝ)
    (H : ∀ t : ZMod p,t≠0 → (S p t)^3=3*(p:ℂ)*S p t+(p:ℂ)*d)
    (s : ZMod p) :
    (triple p s:ℝ)=(p:ℝ)^2+3*p*((roots p s:ℝ)-1)-d+d*(if s=0 then (p:ℝ) else 0) := by
  let w (t : ZMod p) : ℂ := stdAddChar (-(t*s))
  let c : ℂ := (p:ℂ)^3-3*(p:ℂ)^2-(p:ℂ)*d
  have eq (t : ZMod p) : (S p t)^3*w t=3*(p:ℂ)*(S p t*w t)+
      (p:ℂ)*d*w t+(if t=0 then c else 0) := by
    by_cases z : t=0
    · subst t; simp [S_zero,w,c]; ring
    · rw [H t z,if_neg z]; ring
  have phase : ∑ t : ZMod p,w t=if s=0 then (p:ℂ) else 0 := by
    simpa [w] using orth (-s)
  have unweighted := invert_one p s
  change (∑ t : ZMod p, S p t*w t)=_ at unweighted
  have tri := invert_three p s
  change (∑ t : ZMod p,(S p t)^3*w t)=_ at tri
  simp_rw [eq] at tri
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,unweighted,phase] at tri
  have cancel : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  apply Complex.ofReal_injective
  by_cases z : s=0 <;> simp only [z,if_true,if_false] at tri ⊢ <;>
    push_cast <;> apply mul_left_cancel₀ cancel <;> dsimp [c] at tri <;> linear_combination -tri

theorem finite_bound {p : ℕ} [Fact p.Prime] (hp : 19≤p) (d : ℝ) (db : d^2≤4*(p:ℝ))
    (H : ∀ t : ZMod p,t≠0 → (S p t)^3=3*(p:ℂ)*S p t+(p:ℂ)*d) (n : ℤ) :
    primitiveRows p 0 ≤ 2*primitiveRows p n := by
  have bridge (a : ℤ) : primitiveRows p a+(if (a:ZMod p)=0 then 1 else 0)=triple p (a:ZMod p) :=
    primitiveRows_add_zero a
  have rz : roots p 0=1 := by simp [roots,pointCount]
  have hb := bridge 0
  simp only [Int.cast_zero,if_true] at hb
  by_cases z : (n:ZMod p)=0
  · have hn := bridge n
    rw [z,if_pos rfl] at hn
    omega
  · have hn := bridge n
    rw [if_neg z,add_zero] at hn
    have C0 := formula d H 0
    have Cn := formula d H (n:ZMod p)
    rw [rz,if_pos rfl] at C0
    rw [if_neg z,mul_zero,add_zero] at Cn
    have strict := SplitPrimeMassBounds.large_prime_bound (d:=d)
      (r:=(roots p (n:ZMod p):ℝ)) (by exact_mod_cast hp) db (by positivity)
    have h0 : (primitiveRows p 0:ℝ)+1=(triple p 0:ℝ) := by exact_mod_cast hb
    have hc : (primitiveRows p 0:ℝ) ≤ 2*(triple p (n:ZMod p):ℝ) := by
      push_cast at C0
      nlinarith
    rw [hn]
    exact_mod_cast hc

#print axioms formula
#print axioms finite_bound
end ThreeCubesResearch.SplitPrimeFourierCounts
