import ManyIndices

namespace A399669
open Filter Topology

/-- Primes in the partition of 2n+2 that occur in none of the previous L even partitions. -/
def newAcross (L n : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter fun p => p.Prime ∧ (2*n+2-p).Prime ∧
    ∀ j∈Finset.Icc 1 L, ¬(2*n+2-2*j-p).Prime

lemma newAcross_one (n : ℕ) : newAcross 1 n = counts n := by
  ext p
  simp [newAcross,counts,and_comm,and_left_comm]

/-- Refine any reduced residue class to a reduced one whose large members have
all of the specified even predecessors composite. -/
theorem avoid_previous_class (L M y : ℕ) (hM : 0 < M) (hy : y.Coprime M) :
    ∃ N z C : ℕ, 0 < N ∧ M ∣ N ∧ z ≡ y [MOD M] ∧ z.Coprime N ∧
      ∀ q : ℕ, q ≡ z [MOD N] → C < q →
        ∀ j : ℕ, 1 ≤ j → j ≤ L → ¬(q-2*j).Prime := by
  induction L with
  | zero => exact ⟨M,y,2,hM,dvd_rfl,Nat.ModEq.rfl,hy,fun _ _ _ _ hj hj' => by omega⟩
  | succ L ih =>
    obtain ⟨N,z,C,hN,hd,he,hz,hold⟩ := ih
    obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (N+2*(L+1)+1)
    have hNr : N.Coprime r := (pr.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd hN h;omega)).symm
    let a := Nat.chineseRemainder hNr z (2*(L+1))
    have ha : (a:ℕ).Coprime (N*r) := Nat.coprime_mul_iff_right.2 ⟨a.property.1.gcd_eq.trans hz,
      a.property.2.gcd_eq.trans ((pr.coprime_iff_not_dvd.2 (fun h => by
        have := Nat.le_of_dvd (by omega : 0 < 2*(L+1)) h;omega)).symm)⟩
    refine ⟨N*r,a,max C (r+2*(L+1)),Nat.mul_pos hN pr.pos,
      hd.trans (dvd_mul_right ..),(a.property.1.of_dvd hd).trans he,ha,?_⟩
    intro q hq hqC j hj hjL
    by_cases h : j≤L
    · exact hold q ((hq.of_dvd (dvd_mul_right N r)).trans a.property.1) (by omega) j hj h
    · have hj' : j=L+1 := by omega
      have hm := (hq.of_dvd (dvd_mul_left r N)).trans a.property.2
      have hdvd := (Nat.modEq_iff_dvd' (by omega : 2*(L+1) ≤ q)).1 hm.symm
      intro pp
      rcases (hj' ▸ pp).eq_one_or_self_of_dvd r hdvd with h1|h1 <;> omega

/-- Ordered prime pairs give distinct pairs of an index and a new summand. -/
theorem pairs_le_new_mass {L m a B X : ℕ} (P Q : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ 2*B+2*a+4<p ∧ p≤X)
    (hQ : ∀ q∈Q,q.Prime ∧ 2<q ∧ (∀ j, 1≤j → j≤L → ¬(q-2*j).Prime) ∧ q≤X)
    (hclass : ∀ p∈P, ∀ q∈Q, p+q ≡ 2*a+2 [MOD 2*m]) :
    P.card*Q.card ≤ ∑ n ∈ ((Finset.range (X+1)).filter fun n => B<n ∧ n ≡ a [MOD m]),
      (newAcross L n).card := by
  apply pairs_le_witness_mass (newAcross L) P Q (fun p hp => (hP p hp).2)
    (fun q hq => (hQ q hq).2.2.2) hclass
  intro p hp q hq n he
  obtain ⟨hpP,_,_⟩ := hP p hp
  obtain ⟨hqP,hq2,hqc,_⟩ := hQ q hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hpP,
    by rwa [show 2*n+2-p=q by omega],?_⟩
  intro j hj
  obtain ⟨hj1,hjL⟩ := Finset.mem_Icc.1 hj
  rw [show 2*n+2-2*j-p=q-2*j by omega]
  exact hqc j hj1 hjL

/-- Cumulative count in a specified index progression. -/
def previousMass (L m a B X : ℕ) :=
  ∑ n∈((Finset.range (X+1)).filter fun n => B<n ∧ n ≡ a [MOD m]),(newAcross L n).card

/-- Two independently chosen reduced progressions of primes give a uniform lower
bound for the number of pairs not seen in the previous L partitions. -/
theorem previousMass_of_growth (L m a B : ℕ) (hm : 0 < m) (F : ℕ → ℝ) (Y : ℕ → ℕ)
    (hF : ∀ᶠ k : ℕ in atTop, 0 ≤ F k)
    (growth : ∀ d u B' : ℕ, 0<d → u.Coprime d →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop, c*F k ≤ (primes_through d u B' (Y k)).card) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop, c*(F k)^2 ≤ (previousMass L m a B (Y k):ℝ) := by
  let M := 2*m
  have hM : 0 < M := by dsimp [M];omega
  obtain ⟨x,y,hx,hy,hxy⟩ := even_unit_sum m a hm
  obtain ⟨N,z,C,hN,hd,hz,hu,havoid⟩ := avoid_previous_class L M y hM hy
  obtain ⟨c,hc,hP⟩ := growth M x (2*B+2*a+4) hM hx
  obtain ⟨e,he,hQ⟩ := growth N z (max 2 C) hN hu
  refine ⟨c*e,mul_pos hc he,?_⟩
  filter_upwards [hP,hQ,hF] with k hcp heq hFk
  let X := Y k
  let P := primes_through M x (2*B+2*a+4) X
  let Q := primes_through N z (max 2 C) X
  have hp (p) (h : p∈P) : p≤X ∧ p.Prime ∧ p ≡ x [MOD M] ∧ 2*B+2*a+4<p := by
    simpa [P,primes_through,Nat.lt_succ_iff] using h
  have hq (q) (h : q∈Q) : q≤X ∧ q.Prime ∧ q ≡ z [MOD N] ∧ max 2 C < q := by
    simpa [Q,primes_through,Nat.lt_succ_iff] using h
  have hpairs := pairs_le_new_mass (L:=L) P Q (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2,(hp p h).1⟩)
    (fun q h => ⟨(hq q h).2.1,(le_max_left ..).trans_lt (hq q h).2.2.2,
      havoid q (hq q h).2.2.1 ((le_max_right ..).trans_lt (hq q h).2.2.2),(hq q h).1⟩)
    (fun p h q h' => ((hp p h).2.2.1.add (((hq q h').2.2.1.of_dvd hd).trans hz)).trans hxy)
  calc
    (c*e)*(F k)^2 = (c*F k)*(e*F k) := by ring
    _ ≤ (P.card:ℝ)*Q.card := mul_le_mul hcp heq (mul_nonneg he.le hFk) (by positivity)
    _ ≤ _ := by exact_mod_cast hpairs

/-- An unconditional large mass at every sufficiently large geometric scale
already follows from the elementary real-axis prime-progression estimates. -/
theorem previousMass_geometric (L U m a B : ℕ) (hU : 2 ≤ U) (hm : 0 < m) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop,
      c*((U:ℝ)^k)^2 ≤ (previousMass L m a B ((2*U)^k):ℝ) :=
  previousMass_of_growth L m a B hm _ _ (Eventually.of_forall fun _ => by positivity)
    (fun d u B' hd hu => prime_growth_general U d u B' hU hd hu)

end A399669
#print axioms A399669.avoid_previous_class
#print axioms A399669.pairs_le_new_mass

#print axioms A399669.previousMass_geometric
