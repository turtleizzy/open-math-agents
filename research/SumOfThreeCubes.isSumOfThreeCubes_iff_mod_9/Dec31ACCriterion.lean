import Dec31ACPlay
import Dec31ACMass
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Explicit signed criterion with one opening and logarithmically many further queries. Existence at every admissible level is open. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

variable {M Y₀ c₀ d₀ k₀ t₀ : ℕ}

variable {J E : Finset ℕ} {S : ℕ → Vec} {b₁ : ℕ}

open SumOfThreeCubes

def HeightScale (n : ℤ) (j : ℕ) :=
  16 ≤ 2^j ∧ |n| ≤ (2:ℤ)^j ∧ (8*|n|)^4 ≤ (2:ℤ)^j ∧
  1 ≤ bandLimit j ∧ bandLimit j ≤ 2^j

def LogGame (n : ℤ) (j : ℕ) :=
  Play n (2^j) (bandLimit j) ((bandLimit j).primesLE.card+2)

theorem HeightScale.solve (j : ℕ) (a : HeightScale n j) (w : LogGame n j) :
    Represented n := by
  obtain ⟨g,r,t,p,u⟩ := a
  have v : 1 ≤ j := by unfold bandLimit at p;omega
  apply play_suffices g (by simpa using r) (by simpa using t) p u
    (squarefree_primorial _) (mass v) (fun _ h d => h.dvd_primorial_iff.mp d) _ w
  rw [primorial_eq_prod_primesLE, Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primesLE h)]

theorem exp_bound (j : ℕ) (g : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j,g using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2];nlinarith

theorem constant_games (v : cube X=n) :
    ∃ L, ∀ j, L ≤ j → HeightScale n j ∧ LogGame n j := by
  let C := quota n (bandLimit 1) * sz X^3
  refine ⟨4000000 + |n|.toNat + ((8*|n|)^4).toNat + C.toNat,?_⟩
  intro j h
  have a : 4 ≤ j := by omega
  have b : (j:ℤ) < (2:ℤ)^j := by exact_mod_cast Nat.lt_two_pow_self
  have t := exp_bound j a
  refine ⟨⟨Nat.pow_le_pow_right (by decide : (0:ℕ)< 2) a, by omega, by omega,?_,?_⟩,constant_play v ?_⟩
  · unfold bandLimit
    omega
  · exact le_trans (Nat.mul_le_mul_right j (show 4000000 ≤ j by omega))
      (by rw [←sq];exact t)
  have s : (j:ℤ)^2 ≤ (2:ℤ)^j := by exact_mod_cast t
  have x : C < (2:ℤ)^j := by omega
  have r : 1 ≤ (2:ℤ)^j := one_le_pow₀ (by decide)
  have y : 0 ≤ C := by
    have := sz_nonneg X
    unfold C quota
    positivity
  rw [Nat.cast_pow,Nat.cast_ofNat,
    show quota n (bandLimit j)*sz X^3 = C*((j:ℤ)^2)^2 by
      unfold C quota bandLimit;push_cast;ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) s 2) y).trans_lt
    ((mul_lt_mul_of_pos_right x (by positivity : 0 < ((2:ℤ)^j)^2)).trans_le
      (by rw [←pow_succ'];exact pow_le_pow_right₀ r (by decide)))

theorem criterion (n : ℤ) :
    IsSumOfThreeCubes n ↔ ∃ j, HeightScale n j ∧ LogGame n j := by
  constructor
  · rintro ⟨a,b,c,e⟩
    obtain ⟨L,g⟩ := constant_games (n:=n) (X:=![a,b,c]) e.symm
    exact ⟨L,g L le_rfl⟩
  rintro ⟨j,h,w⟩
  obtain ⟨a,b,c,e⟩ := h.solve j w
  exact ⟨a,b,c,e.symm⟩

theorem reduction :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
      ∃ j, HeightScale n j ∧ LogGame n j) := by
  constructor
  · exact fun h n r => (criterion n).mp ((h n).mpr r)
  exact fun h n => ⟨mod_9_of_isSumOfThreeCubes n, fun r => (criterion n).mpr (h n r)⟩

#print axioms constant_games
#print axioms criterion
#print axioms reduction

end
end ThreeCubesResearch.AC
