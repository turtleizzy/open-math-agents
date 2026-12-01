import EveryClassCounts

namespace A399669

/-- Ordered pairs of primes in two specified progressions whose sum is at most N. -/
def pairTriangle (m u v N : ℕ) : Finset (ℕ × ℕ) :=
  ((primes_through m u 0 N).product (primes_through m v 0 N)).filter fun z => z.1+z.2≤N

namespace PairGrid
noncomputable section

def primes (m a : ℕ) (x : ℝ) := (Finset.Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD m]

lemma mem_primes {m a p : ℕ} {x : ℝ} : p∈primes m a x ↔ p.Prime ∧ p ≡ a [MOD m] ∧ (p:ℝ)≤x := by
  simp only [primes,Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hx⟩,hl,ha⟩
    exact ⟨hl,ha,(Nat.le_floor_iff' hp.ne').1 hx⟩
  · rintro ⟨hp,ha,hx⟩
    exact ⟨⟨hp.pos,Nat.le_floor hx⟩,hp,ha⟩

lemma mem_pairTriangle {m u v N p q : ℕ} :
    (p,q)∈pairTriangle m u v N ↔ p.Prime ∧ p ≡ u [MOD m] ∧ q.Prime ∧ q ≡ v [MOD m] ∧ p+q≤N := by
  constructor
  · intro hz
    obtain ⟨hz,hh⟩ := Finset.mem_filter.1 hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.1 hz
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    exact ⟨hp'.1,hp'.2.1,hq'.1,hq'.2.1,hh⟩
  · rintro ⟨hp,hu,hq,hv,hh⟩
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hp,hu,hp.pos⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hq,hv,hq.pos⟩⟩,hh⟩


def point (J i X : ℕ) : ℝ := (i:ℝ)/J*X

private lemma monotone_point {J X : ℕ} : Monotone (fun i => point J i X) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg J)) (Nat.cast_nonneg X)

private lemma full_point {J : ℕ} (hJ : 0<J) (X : ℕ) : point J J X=X := by
  simp [point,show (J:ℝ)≠0 by exact_mod_cast hJ.ne']

private lemma complementary_points {J i : ℕ} (hJ : 0<J) (hi : i≤J) (X : ℕ) :
    point J i X+point J (J-i) X=X := by
  unfold point
  rw [Nat.cast_sub hi]
  field_simp [show (J:ℝ)≠0 by exact_mod_cast hJ.ne']
  ring

def band (m a J i X : ℕ) : Finset ℕ := primes m a (point J (i+1) X) \ primes m a (point J i X)

lemma band_subset (m a J i X : ℕ) : primes m a (point J i X) ⊆ primes m a (point J (i+1) X) := by
  intro p hp
  obtain ⟨hl,hr,hx⟩ := mem_primes.1 hp
  exact mem_primes.2 ⟨hl,hr,hx.trans (monotone_point (Nat.le_succ i))⟩

private lemma mem_band {m a J i X p : ℕ} : p∈band m a J i X ↔ p.Prime ∧ p ≡ a [MOD m] ∧
    point J i X < p ∧ (p:ℝ)≤point J (i+1) X := by
  rw [band,Finset.mem_sdiff,mem_primes,mem_primes]
  constructor
  · rintro ⟨⟨hp,ha,hx⟩,hn⟩
    exact ⟨hp,ha,lt_of_not_ge (fun h => hn ⟨hp,ha,h⟩),hx⟩
  · rintro ⟨hp,ha,hl,hh⟩
    exact ⟨⟨hp,ha,hh⟩,fun h => hl.not_ge h.2.2⟩

def rectangle (m u v J i j X : ℕ) := (band m u J i X).product (primes m v (point J j X))

private lemma disjoint_rectangles (m u v J X : ℕ) (j : ℕ → ℕ) :
    (Finset.range J : Set ℕ).PairwiseDisjoint (fun i => rectangle m u v J i (j i) X) := by
  intro i _ t _ ht
  apply Finset.disjoint_left.2
  rintro ⟨p,q⟩ hi ht'
  obtain ⟨_,_,hil,hiu⟩ := mem_band.1 (Finset.mem_product.1 hi).1
  obtain ⟨_,_,htl,htu⟩ := mem_band.1 (Finset.mem_product.1 ht').1
  obtain h|h := lt_or_gt_of_ne ht
  · exact htl.not_ge (hiu.trans (monotone_point h))
  · exact hil.not_ge (htu.trans (monotone_point h))

/-- The two staircase counts bound the exact finite triangular region at every cutoff. -/
theorem rectangle_bounds (m u v J X : ℕ) (hJ : 0<J) :
    (∑ i∈Finset.range J,(rectangle m u v J i (J-(i+1)) X).card) ≤ (pairTriangle m u v X).card ∧
    (pairTriangle m u v X).card ≤ ∑ i∈Finset.range J,(rectangle m u v J i (J-i) X).card := by
  constructor
  · rw [←Finset.card_biUnion (disjoint_rectangles m u v J X (fun i => J-(i+1)))]
    apply Finset.card_le_card
    rintro ⟨p,q⟩ hz
    obtain ⟨i,hi,hrect⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hband,hq⟩ := Finset.mem_product.1 hrect
    obtain ⟨hp,hu,_,hp'⟩ := mem_band.1 hband
    obtain ⟨hq,hv,hq'⟩ := mem_primes.1 hq
    have he := complementary_points hJ (Finset.mem_range.1 hi) X
    exact mem_pairTriangle.2 ⟨hp,hu,hq,hv,by exact_mod_cast (show (p:ℝ)+q≤X by linarith)⟩
  · rw [←Finset.card_biUnion (disjoint_rectangles m u v J X (fun i => J-i))]
    apply Finset.card_le_card
    rintro ⟨p,q⟩ hz
    obtain ⟨hp,hu,hq,hv,hsum⟩ := mem_pairTriangle.1 hz
    have hx : (p:ℝ)≤point J J X := by rw [full_point hJ];exact_mod_cast (show p≤X by omega)
    have ex : ∃ j : ℕ,(p:ℝ)≤point J j X := ⟨J,hx⟩
    have hle := Nat.find_min' ex hx
    have hhi := Nat.find_spec ex
    have hn0 : Nat.find ex ≠ 0 := by
      intro hz
      rw [hz] at hhi
      simp [point] at hhi
      exact hp.ne_zero hhi
    obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hlo : point J i X < p := lt_of_not_ge (Nat.find_min ex (by omega : i<Nat.find ex))
    have hsum' : (p:ℝ)+q≤X := by exact_mod_cast hsum
    have hh := complementary_points hJ (show i≤J by omega) X
    refine Finset.mem_biUnion.2 ⟨i,Finset.mem_range.2 (by omega),Finset.mem_product.2 ⟨?_,?_⟩⟩
    · exact mem_band.2 ⟨hp,hu,hlo,by simpa only [he] using hhi⟩
    · exact mem_primes.2 ⟨hq,hv,by linarith⟩

end
end PairGrid
end A399669
