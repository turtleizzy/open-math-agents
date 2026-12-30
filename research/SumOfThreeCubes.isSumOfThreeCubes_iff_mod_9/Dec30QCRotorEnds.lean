import Dec30QCRotorPad

/-! All nearly pure prime powers give one integer numerator. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


variable {M Y L : ℕ} {w : ℤ}

theorem Base.prod_single (P : Base) (i : I) (a : ℕ) :
    P.prod (Pi.single i a) = P.p i ^ a := by
  unfold prod
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def Narrow (P : Base) (m M Y L : ℕ) (w : ℤ) : Prop :=
  ∀ v : V, Y ≤ L*P.prod v → L*P.prod v ≤ M*Y →
    ∃ u : ℤ, Ready m (M^2) w u (L*P.prod v)

theorem Narrow.ends (h : Narrow P m M Y L w) (hM : ∀ i, P.p i ≤ M)
    (hY : 0 < Y) (hL : 0 < L) (cap : L ≤ M*Y) :
    ∃ u : ℤ, ∃ v : V, ∀ i, Pad (P.p i) Y L (v i) ∧
      Ready m (M^2) w u (L*P.p i ^ v i) := by
  choose v hv using fun i => Pad.exists (P.prime i).one_lt hL Y
  have f : ∀ i j : I, ∀ a b : ℕ,
      Y ≤ L*P.p j^a*P.p i^b → L*P.p j^a*P.p i^b ≤ M*Y →
      ∃ u : ℤ, Ready m (M^2) w u (L*P.p j^a*P.p i^b) := by
    intro i j a b
    have d := h (Pi.single j a + Pi.single i b)
    rw [Base.prod_add,Base.prod_single,Base.prod_single,← mul_assoc] at d
    exact d
  have p := h (Pi.single 0 (v 0))
  rw [Base.prod_single] at p
  obtain ⟨u,hu⟩ := p (hv 0).high ((hv 0).cap (hM 0) cap)
  refine ⟨u,v,fun i => ⟨hv i,?_⟩⟩
  have e : Pad (P.p 0) Y (L*P.p i^v i) 0 :=
    ⟨by simpa using (hv i).high,by simp⟩
  simpa only [pow_zero,mul_one] using Ready.walk (P.prime 0).one_lt (hM 0)
    (P.prime i).one_lt (hM i) hY hL (f 0 i) (hv 0) hu (v i) ((hv i).cap (hM i) cap) 0 e

theorem Base.prod_dvd_int (P : Base) (v : V) {u : ℤ}
    (h : ∀ i, (P.p i:ℤ)^v i ∣ u) : (P.prod v:ℤ) ∣ u := by
  rw [Base.prod,Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime
  · intro i j ne
    exact (((Nat.coprime_primes (P.prime i) (P.prime j)).mpr
      (P.inj.ne ne)).pow (v i) (v j)).isCoprime
  · intro i
    rw [Nat.cast_pow]
    exact h i

#print axioms Narrow.ends
#print axioms Base.prod_dvd_int

end
end Rotor

end ThreeCubesResearch.QC
