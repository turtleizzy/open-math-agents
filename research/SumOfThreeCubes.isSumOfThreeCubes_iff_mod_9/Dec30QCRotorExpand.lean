import Dec30QCRotorAxis
import Dec30QCRotorTwist

/-! Amplification of a first nonzero digit at nearly unit real scale. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Law.full (hx : Law P x) (i : I) {d : ℕ} (hn : x (Rotor.ax i (-(d:ℤ))) ≠ 0)
    (he : x (Rotor.ax i (-(d:ℤ)+1)) = 0) {a : ℕ} (hd : d ≤ a) :
    addOrderOf (x (Rotor.ax i (-(a:ℤ)))) = P.p i ^ (a-d+1) := by
  let _ : Fact (P.p i).Prime := ⟨P.prime i⟩
  apply addOrderOf_eq_prime_pow
  · rw [← hx.ax, ← ax_add, show -(a:ℤ)+((a-d:ℕ):ℤ) = -d by omega]
    exact hn
  · rw [← hx.ax, ← ax_add, show -(a:ℤ)+((a-d+1:ℕ):ℤ) = -d+1 by omega]
    exact he

omit ρ in
theorem roundup (hk : 0 < k) (d M : ℕ) :
    ∃ a : ℕ, d ≤ a ∧ k ∣ a ∧ M ≤ a-d+1 ∧ a-d+1 ≤ M+k+1 := by
  let n := d + M
  let a := k * (n/k + 1)
  have ha : n < a := by
    dsimp [a]
    rw [mul_add, mul_one]
    have h := Nat.mod_lt n hk
    have e := Nat.mod_add_div n k
    omega
  have hb : a ≤ n+k := by
    dsimp [a]
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n k) _
  exact ⟨a,by dsimp [n] at *; omega,dvd_mul_right _ _,by dsimp [n] at *; omega,
    by dsimp [n] at *; omega⟩

theorem Base.amplify_one (P : Base) (hk : 0 < k) (he : 0 < ε)
    {i j l : I} (hj : j ≠ i) (hl : l ≠ i) (hj' : j ≠ l) :
    ∃ N : ℕ, ∀ d > N, ∀ x : X, Law P x → x (ax i (-(d:ℤ))) ≠ 0 →
      x (ax i (-(d:ℤ)+1)) = 0 → ∀ t : T, ∃ g : G, |P.w (k • g)| < ε ∧
      dist (x (k • g)) t < ε := by
  obtain ⟨M,hm⟩ := power_net (P.prime i) (P.odd i) (P.prime j).one_lt
    ((Nat.coprime_primes (P.prime j) (P.prime i)).mpr (P.inj.ne hj)) hk he
  let f (m : ℕ) := (P.p i ^ m).totient
  have hf (m : ℕ) : 0 < f m := Nat.totient_pos.mpr (pow_pos (P.prime i).pos _)
  choose D hD using fun m => P.compensate (i:=i) hj' hk he (hf m)
  refine ⟨k * (Finset.range (M+k+1+1)).sup D,fun d hd x hx hn he' t => ?_⟩
  obtain ⟨a,ha,da,hm',hup⟩ := roundup hk d M
  let m := a-d+1
  have hd' : k * D m ≤ a :=
    (Nat.mul_le_mul_left k (Finset.le_sup (f:=D) (Finset.mem_range.mpr (Nat.lt_succ_of_le hup)))).trans
      (hd.le.trans ha)
  have ht := hx.full i hn he' ha
  obtain ⟨u,hu⟩ := hm m hm' _ t ht
  obtain ⟨b,hb⟩ := da
  rw [hb] at hd'
  obtain ⟨v,w,hw⟩ := hD m b (Nat.le_of_mul_le_mul_left hd' hk) (u%f m) (Nat.mod_lt _ (hf m))
  let g := ax i (-(b:ℤ)) + ax j (↑(u%f m + f m*v:ℕ)) + ax l (↑(f m*w:ℕ))
  have eg : k • g = ax i (-(a:ℤ)) + ax j (↑(k*(u%f m + f m*v):ℕ)) +
      ax l (↑(k*(f m*w):ℕ)) := by
    simp only [g, smul_add, ax_smul, hb, Nat.cast_mul, mul_neg]
  refine ⟨g,?_,?_⟩
  · exact hw
  · rw [eg,hx.ax,hx.ax,P.rotate_at hj hl ht k u v w]
    exact hu

#print axioms Base.amplify_one

end
end Rotor

end ThreeCubesResearch.QC
