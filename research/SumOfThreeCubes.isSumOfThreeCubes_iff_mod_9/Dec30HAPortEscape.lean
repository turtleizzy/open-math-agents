import Dec30HAPortThreshold
import Dec30HAGridEscape

/-! The number of coprime factors can absorb any fixed polynomial size of a common multiplier. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


open Grid
variable {F : ℕ → Vec → ℤ} {R : ℕ → ℕ → Vec} {L : ℕ} {tP : Grid.Table}

theorem supported_span (m k L : ℕ) (p : Grid.Table) (x : Point) :
    ∃ j : ℕ, Grid.span m k L p x x ∣ overhead (m*k) p^j := by
  let z := stretch m L x
  let r s := Nat.log (p s) (2^weight (m*k) L z z s)
  refine ⟨∑ s ∈ corners (m*k),r s,?_⟩
  rw [←prod_pow_eq_pow_sum]
  unfold Grid.span block
  apply prod_dvd_prod_of_dvd
  intro s u
  exact pow_dvd_pow_of_dvd ((dvd_prod_of_mem p u).trans (dvd_mul_right _ _)) (r s)

theorem escape (h : Frame M m k tP) (c : 0 < C)
    (rows : ∀ i < m, Row n (R i)) (t : ∀ i < m, Test n C M Q (R i) (F i))
    (e : k+1=r*5) (ap : 0 < a) (ac : M.Coprime a)
    (l : a*2^L ≤ Q) (s : Q ≤ 2*(a*2^L)) (f : a*2^L ≤ (2^L)^r) :
    ∃ g : ℕ, M.Coprime g ∧ 0 < g ∧ 2^L ≤ overhead (m*k) tP * g ∧ g ≤ 2^L ∧
    (∃ j : ℕ, g ∣ overhead (m*k) tP^j) ∧
    ∀ i < m, ∀ X, Hit n (R i) (a*g*(Q*Q)) X →
      ((a*2^L:ℕ):ℤ)^4 ≤ 2*C*((overhead (m*k) tP^r:ℕ):ℤ)^5*(1+sz X) := by
  let N := a*2^L
  let H := overhead (m*k) tP
  let G := Grid.span m k L tP
  let P (i g : ℕ) (z : ℤ) :=
    0 < g ∧ M.Coprime g ∧ ∃ X, Hit n (R i) (a*g*(Q*Q)) X ∧ small C (H^r) N X ∧ F i X=z
  have np : 0 < N := Nat.mul_pos ap (Nat.two_pow_pos _)
  have qp : 0 < Q := np.trans_le l
  have hp : 0 < H := h.pr.overhead
  have edge (x y) (b : Near m x y) (i) (u : i < m) (z w)
      (e' : P i (G x x) z) (f' : P i (G y y) w) : z = w := by
    obtain ⟨ex,_,X,d,v,rfl⟩ := e'
    obtain ⟨ey,_,Y,b',j,rfl⟩ := f'
    have r' : N ≤ H^r*(a*G x y) := by
      have l' := Nat.mul_le_mul_left a (h.lower L b)
      rw [mul_left_comm] at l'
      exact l'.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : r ≠ 0) _))
    apply (t i u).lock c (Nat.pow_pos hp) (Nat.mul_pos ap (h.pr.pos ..))
      (ac.mul_right (h.coprime L x y)) l r' _ _ v j
    · exact Hit.down (rows i u) d (by positivity)
        (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left a (block_dvd ..)) _)
    have r'' : G x y ∣ G y y := by unfold G Grid.span;rw [block_comm];exact block_dvd ..
    exact Hit.down (rows i u) b' (by positivity)
      (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left a r'') _)
  have fits (i) (u : i < m) (g z) (e' : P i g z) :
      ∃ a : ℤ, a ≠ 0 ∧ (H:ℤ)^((k+1)*1)*|a| < ((2:ℤ)^L)^((k+1)*1) ∧
      ∀ b, P i b z → (b:ℤ)^1 ∣ a := by
    obtain ⟨gp,co,X,d,k',rfl⟩ := e'
    obtain ⟨ne,o⟩ := (t i u).limit c np (Nat.mul_pos ap gp) (ac.mul_right co) s d k'
    refine ⟨F i X,ne,?_,?_⟩
    · rw [mul_one,e,pow_mul,pow_mul,←Nat.cast_pow]
      exact o.trans_le (pow_le_pow_left₀ (by positivity)
        (show (N:ℤ) ≤ ((2:ℤ)^L)^r by exact_mod_cast f) _)
    intro b fb
    obtain ⟨bp,v,Y,j,_,r⟩ := fb
    rw [pow_one,←r]
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left b a)).trans
      ((t i u).tag _ (Nat.mul_pos ap bp) (ac.mul_right v) Y j).2.1
  obtain ⟨x,_,no⟩ := h.escape L 1 P edge fits
  have gp : 0 < G x x := h.pr.pos ..
  have co := h.coprime L x x
  refine ⟨G x x,co,gp,h.lower L (identical x m),block_upper ..,supported_span ..,?_⟩
  intro i u X v
  by_contra! bad
  exact no i u (F i X) ⟨gp,co,X,v,bad,rfl⟩

#print axioms escape


end Port

end
end ThreeCubesResearch.HA
