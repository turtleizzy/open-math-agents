import Dec30SieveSmall

/-! Splitting a divisor of a shifted prime into the short exceptional range or the sieved rectangle. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

variable {C K B : ℕ} {J : ℝ} {E : ℕ → ℕ → Prop}

def Rare (E : ℕ → ℕ → Prop) (J : ℝ) := 0≤ J ∧
  ∀ (A : Finset ℕ) (D : ℕ), (∀ p ∈ A, Nat.Prime p ∧ ∃ j, 0< j ∧ j≤ D ∧ E p j) →
    theta A ≤ J*D^2

def Covered (E : ℕ → ℕ → Prop) (C p : ℕ) : Prop :=
  ∃ j : ℕ, j ∣ p-1 ∧ j^2≤ C^2*p ∧ E p j

def Early (E : ℕ → ℕ → Prop) (K R p : ℕ) : Prop :=
  ∃ j, 0< j ∧ j≤ R^8/K ∧ E p j

theorem early_bound (r : Rare E J) (k : 0< K) (R : ℕ) {A : Finset ℕ}
    (e : ∀ p ∈ A, p.Prime ∧ Early E K R p) :
    theta A ≤ (J/K^2)*(R:ℝ)^16 := by
  apply (r.2 _ _ e).trans
  have b : ((R^8/K:ℕ):ℝ) ≤ (R:ℝ)^8/K := by
    apply (le_div_iff₀ (by exact_mod_cast k : (0:ℝ)< K)).mpr
    exact_mod_cast Nat.div_mul_le_self (R^8) K
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2) r.1).trans ?_
  exact le_of_eq (by ring)

theorem inside (k : 0< K) (h : 2≤ R) (a : Nat.Prime p) (b : p≤ R^16)
    (u : Covered E C p) (v : ¬Early E K R p) :
    ∃ x y : ℕ, x<(C+1)*R^8 ∧ y< K*R^8 ∧ x*y+1=p := by
  obtain ⟨j,d,l,e⟩ := u
  have f := a.two_le
  have n : 0< p-1 := by omega
  have i := Nat.pos_of_dvd_of_pos d n
  have w : R^8< j*K := by
    by_contra! t
    exact v ⟨j,i,(Nat.le_div_iff_mul_le k).mpr t,e⟩
  have y : j≤ C*R^8 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    exact l.trans ((Nat.mul_le_mul_left _ b).trans_eq (by ring))
  have z : 0< R^8 := pow_pos (by omega) _
  obtain ⟨m,t⟩ := d
  refine ⟨j,m,by rw [Nat.add_mul,one_mul];omega,?_,by omega⟩
  have c : j*m< R^16 := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=R^8)
  calc
    R^8*m ≤ j*K*m := Nat.mul_le_mul_right _ w.le
    _ = K*(j*m) := by ring
    _ < K*R^16 := Nat.mul_lt_mul_of_pos_left c k
    _ = R^8*(K*R^8) := by ring

#print axioms early_bound
#print axioms inside

end

end ThreeCubesResearch.Sieve
