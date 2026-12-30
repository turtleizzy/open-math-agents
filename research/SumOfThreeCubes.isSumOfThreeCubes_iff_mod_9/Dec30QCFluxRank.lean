import Dec30QCFluxDegree

/-! Independent divided derivatives after specialization at a regular point. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

def minor (p q : ℕ → Poly) (i j : ℕ) := p i*q j - q i*p j

structure Jet (l m : ℚ) (p q : ℕ → Poly) : Prop where
  rowP (i : ℕ) : ((i:Poly)+1)*p (i+1) =
    D l m*derivative (p i)-(B l m+i*derivative (D l m))*p i-U l m*q i
  rowQ (i : ℕ) : ((i:Poly)+1)*q (i+1) =
    D l m*derivative (q i)+(V l m-B l m-i*derivative (D l m))*q i+W l m*p i

variable {p q : ℕ → Poly} {a : ℚ}

theorem Jet.initial (s : Jet l m p q) : minor p q 1 0 = det l m (p 0) (q 0) := by
  have hp := s.rowP 0
  have hq := s.rowQ 0
  simp only [Nat.cast_zero,zero_add,one_mul] at hp hq
  unfold minor det
  rw [hp,hq]
  ring

theorem Jet.deriv_minor (s : Jet l m p q) (i j : ℕ) :
    D l m*derivative (minor p q i j) =
    ((i:Poly)+1)*minor p q (i+1) j + ((j:Poly)+1)*minor p q i (j+1) -
       (V l m-2*B l m-((i:Poly)+j)*derivative (D l m))*minor p q i j := by
  unfold minor
  rw [derivative_sub,derivative_mul,derivative_mul]
  linear_combination -(q j)*(s.rowP i) + (p j)*(s.rowQ i) +
    (q i)*(s.rowP j) - (p i)*(s.rowQ j)

theorem Jet.minor_orders (s : Jet l m p q) (ha : (D l m).eval a ≠ 0)
    (hz : ∀ i ≤ j, ∀ k ≤ j, (minor p q i k).eval a=0) (r i k : ℕ)
    (hi : i+r ≤ j) (hk : k+r ≤ j) : (X-C a)^(r+1) ∣ minor p q i k := by
  induction r generalizing i k with
  | zero =>
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (hz i hi k hk)
  | succ r ih =>
    have hm := ih i k (by omega) (by omega)
    apply ICN.Thue.raise ha hm
    rw [s.deriv_minor]
    exact dvd_sub (dvd_add
      (dvd_mul_of_dvd_right (ih (i+1) k (by omega) (by omega)) _)
      (dvd_mul_of_dvd_right (ih i (k+1) (by omega) (by omega)) _))
      (dvd_mul_of_dvd_right hm _)

theorem Jet.rank (s : Jet l m p q) (hd : 0 < d)
    (hp : (p 0).natDegree ≤ d) (hq : (q 0).natDegree ≤ d)
    (hp0 : (p 0).eval 0=0) (hq0 : (q 0).eval 0≠0)
    (he : X^(h+1) ∣ E l m (p 0) (q 0)) (hj : 2*d+5 < h+j)
    (ha : a≠0) (hn : (D l m).eval a≠0) :
    ∃ i ≤ j, ∃ k ≤ j, (minor p q i k).eval a ≠ 0 := by
  by_contra! hz
  have ht := (order_bound hp hq hd hp0 hq0 he).1
  have hw := s.minor_orders hn hz (j-1) 1 0 (by omega) (by omega)
  rw [s.initial,Nat.sub_add_cancel (by omega : 1 ≤ j)] at hw
  have cp : IsCoprime X (X-C a) := ICN.Thue.x_coprime_of_eval (by simp [ha])
  have both := cp.pow_left.pow_right.mul_dvd (det_dvd hp0 hq0 he) hw
  have bad := natDegree_le_of_dvd both (det_ne hp0 hq0)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow,natDegree_pow,natDegree_X_sub_C] at bad
  have := degree_det (l:=l) (m:=m) hp hq hd
  omega

theorem Jet.nonvanishing (s : Jet l m p q) (hd : 0 < d)
    (hp : (p 0).natDegree ≤ d) (hq : (q 0).natDegree ≤ d)
    (hp0 : (p 0).eval 0=0) (hq0 : (q 0).eval 0≠0)
    (he : X^(h+1) ∣ E l m (p 0) (q 0)) (hj : 2*d+5 < h+j)
    (ha : a≠0) (hn : (D l m).eval a≠0) (r : ℚ) :
    ∃ i ≤ j, (p i).eval a ≠ r*(q i).eval a := by
  obtain ⟨i,hi,k,hk,hm⟩ := s.rank hd hp hq hp0 hq0 he hj ha hn
  by_contra! hz
  apply hm
  simp only [minor,eval_sub,eval_mul,hz i hi,hz k hk]
  ring

#print axioms Jet.deriv_minor
#print axioms Jet.rank
#print axioms Jet.nonvanishing

end
end Flux

end ThreeCubesResearch.QC
