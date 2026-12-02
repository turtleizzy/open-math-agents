import HBMTranslatedCompletedEnergy

/-! Transfer the original two-modulus sum of (5.3), d₁d₂=n, to the
divisor-weighted frequency energy. d₁ may be restricted to any interval. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFactorPairsEnergy
open Finset HBMTranslatedFareyCluster HBMTranslatedIntegerCube HBMTranslatedFrequencyReduction
  HBMTranslatedHighDenominator HBMTranslatedPrimitiveTriples HBMTranslatedCompletedEnergy

def residues (m : ℕ) : Finset (Fin 3→ℕ) := Fintype.piFinset fun _ => range m

def rows (c N B : ℕ) : Finset Row :=
  (Ioc N B).biUnion fun n => (residues (c*n)).image fun b => (n,b)

theorem mem_rows (c N B : ℕ) (w : Row) :
    w∈rows c N B ↔ N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1 := by
  constructor
  · intro h
    obtain ⟨n,hn,hb⟩ := mem_biUnion.1 h
    obtain ⟨b,hnum,e⟩ := mem_image.1 hb
    subst w
    change b∈Fintype.piFinset (fun (_ : Fin 3) => range (c*n)) at hnum
    exact ⟨(mem_Ioc.1 hn).1,(mem_Ioc.1 hn).2,fun i => (show b i<c*n from mem_range.1 (Fintype.mem_piFinset.1 hnum i))⟩
  · rintro ⟨lo,hi,h⟩
    exact mem_biUnion.2 ⟨w.1,mem_Ioc.2 ⟨lo,hi⟩,mem_image.2 ⟨w.2,Fintype.mem_piFinset.2
      (fun i => mem_range.2 (h i)),rfl⟩⟩

theorem sum_rows (c N B : ℕ) (W : Row→ℝ) :
    (∑ w ∈ rows c N B,W w)=∑ n ∈ Ioc N B,∑ b ∈ residues (c*n),W (n,b) := by
  classical
  unfold rows
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro n _
    exact sum_image (fun _ _ _ _ e => congrArg Prod.snd e)
  · intro n _ m _ ne
    apply disjoint_left.2
    intro w hw hm
    obtain ⟨b,_,rfl⟩ := mem_image.1 hw
    obtain ⟨a,_,e⟩ := mem_image.1 hm
    exact ne (congrArg Prod.fst e).symm

def pairEnergy (c : ℕ) (D : Finset (ℕ×ℕ)) (U : Finset Vec) (a : Vec→ℂ) : ℝ :=
  ∑ p ∈ D,(1:ℝ)/(p.1*p.2:ℕ)^2*
    ∑ b ∈ residues (c*(p.1*p.2)),‖∑ v ∈ U,a v*ip (c*(p.1*p.2),b) v‖^2

theorem comparison {c N B : ℕ} (D : Finset (ℕ×ℕ))
    (valid : ∀ p∈D,N<p.1*p.2 ∧ p.1*p.2≤B) (U : Finset Vec) (a : Vec→ℂ) :
    pairEnergy c D U a≤energy c (rows c N B) U a := by
  classical
  let f (n : ℕ) := (1:ℝ)/(n:ℝ)^2*∑ b ∈ residues (c*n),‖∑ v ∈ U,a v*ip (c*n,b) v‖^2
  let tag (p : ℕ×ℕ) := p.1*p.2
  have into (p) (hp : p∈D) : tag p∈Ioc N B := mem_Ioc.2 (valid _ hp)
  change (∑ p ∈ D,f (tag p))≤_
  rw [←sum_fiberwise_of_maps_to into,energy,sum_rows]
  apply sum_le_sum
  intro n hn
  have np : 0<n := (Nat.zero_le _).trans_lt (mem_Ioc.1 hn).1
  let sub := D.filter fun p => tag p=n
  have cnt : sub.card≤n.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      apply Nat.mem_divisors.2 ⟨?_,np.ne'⟩
      rw [←(mem_filter.1 hp).2]
      exact dvd_mul_right ..
    · intro p hp w hw eq
      have e := (mem_filter.1 hp).2.trans (mem_filter.1 hw).2.symm
      have p0 : 0<p.1 := Nat.pos_of_dvd_of_pos ((mem_filter.1 hp).2 ▸ dvd_mul_right p.1 p.2) np
      dsimp only [tag] at e
      rw [←eq] at e
      exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left p0 e)
  have fp : 0≤f n := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = ∑ _p ∈ sub,f n := sum_congr rfl (fun p hp => congrArg f (mem_filter.1 hp).2)
    _ = (sub.card:ℝ)*f n := by simp
    _ ≤ (n.divisors.card:ℝ)*f n := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) fp
    _ = _ := by dsimp only [f,frequency];rw [←mul_assoc,←div_eq_mul_one_div,mul_sum]
#print axioms comparison
end ThreeCubesResearch.HBMTranslatedFactorPairsEnergy
