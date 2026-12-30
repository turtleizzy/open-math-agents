import Dec30QCDrawPick

/-! Counting the independent slope choices visible modulo a divisor. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m}

namespace Pack

variable (K : Pack A)

def rest (d : ℕ) := univ.filter fun p : K.P => p.val ∣ d

def Gd (d : ℕ) := ∏ p ∈ K.rest d, p.val

abbrev Labels (d : ℕ) := ∀ p : K.rest d, K.Choices p.val

variable {d : ℕ}

theorem restrict (hd : 0 < d) : (K.rest d).card ≤ d.primeFactors.card := by
  apply card_le_card_of_injOn (fun p => p.val)
  · intro p hp
    exact Nat.mem_primeFactors.mpr ⟨K.prime p,(mem_filter.mp hp).2,hd.ne'⟩
  exact fun _ _ _ _ e => Subtype.ext e

theorem capacity (hd : 0 < d) :
    (K.Gd d)^2 ≤ 24^d.primeFactors.card * Fintype.card (K.Labels d) := by
  rw [Gd,← prod_attach,Fintype.card_pi]
  calc
    _ = ∏ p : K.rest d, p.val.val^2 := by rw [prod_pow]; rfl
    _ ≤ ∏ p : K.rest d, 24 * Fintype.card (K.Choices p.val) := by
      apply prod_le_prod'
      intro p _
      rw [Fintype.card_coe]
      exact K.many _
    _ = 24^(K.rest d).card * _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (K.restrict hd))

theorem active : d.gcd K.M ≤ A.B^4 * K.Gd d := by
  let T := univ.filter fun p : K.P => ¬ p.val ∣ d
  let W := ∏ p ∈ T, p.val
  have cp : W.Coprime d := by
    apply Nat.Coprime.prod_left
    intro p e
    exact (K.prime p).coprime_iff_not_dvd.mpr (mem_filter.mp e).2
  have e : K.M = A.B^4 * K.Gd d * W := by
    rw [M,mul_assoc]
    congr 1
    exact (prod_attach K.P id).symm.trans
      (prod_filter_mul_prod_filter_not univ (fun p : K.P => p.val ∣ d) (fun p => p.val)).symm
  rw [e,Nat.gcd_comm,cp.gcd_mul_right_cancel]
  have pos : 0 < K.Gd d := prod_pos fun p _ => (K.prime p).pos
  exact Nat.le_of_dvd (Nat.mul_pos (pow_pos A.pos _) pos) (Nat.gcd_dvd_left ..)

def replace (x : K.Base) (y : K.Labels d) : K.Base :=
  fun p => if h : p ∈ K.rest d then y ⟨p,h⟩ else x p

theorem restore {x x' : K.Base} {y y' : K.Labels d}
    (h : K.replace x y = K.replace x' y')
    (same : ∀ p ∈ K.rest d, x p = x' p) : x=x' ∧ y=y' := by
  constructor
  · funext p
    by_cases e : p ∈ K.rest d
    · exact same p e
    simpa [replace,e] using congrFun h p
  funext p
  simpa [replace,p.property] using congrFun h p.val

#print axioms active
#print axioms restore
#print axioms capacity

end Pack

end Draw

end ThreeCubesResearch.QC
