import Mathlib

/-! A lower bound for the exact-level count using only total counts on
three nontrivial cube dilates. The local numerical main terms in the
companion note do not enter the set identity. -/
namespace ThreeCubesResearch.CoprimeTwistCountIntersection

abbrev Triple := ℤ × ℤ × ℤ

noncomputable def points (n h : ℤ) : Finset Triple :=
  ((Finset.Icc (-h) h) ×ˢ ((Finset.Icc (-h) h) ×ˢ (Finset.Icc (-h) h))).filter
    fun t => t.1^3 + t.2.1^3 + t.2.2^3 = n

def scale (d : ℤ) (t : Triple) : Triple := (d*t.1, d*t.2.1, d*t.2.2)

private theorem scale_inj {d : ℤ} (hd : d ≠ 0) : Function.Injective (scale d) := by
  rintro ⟨a,b,c⟩ ⟨e,f,g⟩ h
  simpa [scale, hd] using h

private theorem mem_scale {n h d : ℤ} (hd : 0 < d) (t : Triple) :
    scale d t ∈ points (d^3*n) (d*h) ↔ t ∈ points n h := by
  rcases t with ⟨x,y,z⟩
  simp only [scale,points,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
    neg_mul_eq_mul_neg, mul_le_mul_iff_right₀ hd, mul_pow, ← mul_add]
  simp [hd.ne']

private theorem image_mem {n h d : ℤ} (hd : 0 < d) (t : Triple) :
    t ∈ (points n h).image (scale d) ↔
      t ∈ points (d^3*n) (d*h) ∧ d ∣ t.1 ∧ d ∣ t.2.1 ∧ d ∣ t.2.2 := by
  constructor
  · rintro hh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
    exact ⟨(mem_scale hd _).2 ha, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rcases t with ⟨x,y,z⟩
    rintro ⟨ht, ⟨a,rfl⟩, ⟨b,rfl⟩, ⟨c,rfl⟩⟩
    exact Finset.mem_image.mpr ⟨(a,b,c), (mem_scale hd _).1 ht, rfl⟩

theorem total_count (n H p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q) :
    (points (p^3*n) (p*H)).card + (points (q^3*n) (q*H)).card ≤
      (points ((p*q)^3*n) ((p*q)*H)).card + (points n H).card := by
  let P := (points (p^3*n) (p*H)).image (scale q)
  let Q := (points (q^3*n) (q*H)).image (scale p)
  let T := points ((p*q)^3*n) ((p*q)*H)
  let I := (points n H).image (scale (p*q))
  have mP (t : Triple) : t ∈ P ↔ t ∈ T ∧ q ∣ t.1 ∧ q ∣ t.2.1 ∧ q ∣ t.2.2 := by
    unfold P T
    rw [show (p*q)^3*n = q^3*(p^3*n) by ring,
      show (p*q)*H = q*(p*H) by ring]
    exact image_mem (n:=p^3*n) (h:=p*H) hq t
  have mQ (t : Triple) : t ∈ Q ↔ t ∈ T ∧ p ∣ t.1 ∧ p ∣ t.2.1 ∧ p ∣ t.2.2 := by
    unfold Q T
    rw [show (p*q)^3*n = p^3*(q^3*n) by ring,
      show (p*q)*H = p*(q*H) by ring]
    exact image_mem (n:=q^3*n) (h:=q*H) hp t
  have hun : P ∪ Q ⊆ T := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact ((mP t).1 h).1
    · exact ((mQ t).1 h).1
  have hin : P ∩ Q ⊆ I := by
    intro t ht
    obtain ⟨ht,hx,hy,hz⟩ := (mP t).1 (Finset.mem_inter.mp ht).1
    rename_i hab
    obtain ⟨_,kx,ky,kz⟩ := (mQ t).1 (Finset.mem_inter.mp hab).2
    exact (image_mem (n:=n) (h:=H) (mul_pos hp hq) t).2
      ⟨ht, hc.mul_dvd kx hx, hc.mul_dvd ky hy, hc.mul_dvd kz hz⟩
  have hcard := Nat.add_le_add (Finset.card_le_card hun) (Finset.card_le_card hin)
  rw [Finset.card_union_add_card_inter] at hcard
  simpa [P,Q,T,I,Finset.card_image_of_injective _ (scale_inj hq.ne'),
    Finset.card_image_of_injective _ (scale_inj hp.ne'),
    Finset.card_image_of_injective _ (scale_inj (mul_pos hp hq).ne')] using hcard

theorem point_of_strict (n H p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q)
    (h : (points ((p*q)^3*n) ((p*q)*H)).card <
      (points (p^3*n) (p*H)).card + (points (q^3*n) (q*H)).card) :
    ∃ x y z : ℤ, x^3 + y^3 + z^3 = n ∧
      -H ≤ x ∧ x ≤ H ∧ -H ≤ y ∧ y ≤ H ∧ -H ≤ z ∧ z ≤ H := by
  have Hc := total_count n H p q hp hq hc
  have hn : 0 < (points n H).card := by omega
  obtain ⟨⟨x,y,z⟩, ht⟩ := Finset.card_pos.mp hn
  simp only [points,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at ht
  exact ⟨x,y,z,ht.2,ht.1.1.1,ht.1.1.2,ht.1.2.1.1,ht.1.2.1.2,
    ht.1.2.2.1,ht.1.2.2.2⟩

theorem margin {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < (2-1/p^2) + (2-1/q^2) - (2-1/p^2)*(2-1/q^2) := by
  have up : 0 < p^2 := by positivity
  have uq : 0 < q^2 := by positivity
  field_simp
  nlinarith [sq_nonneg (p-1),sq_nonneg (q-1)]

end ThreeCubesResearch.CoprimeTwistCountIntersection

#print axioms ThreeCubesResearch.CoprimeTwistCountIntersection.total_count
#print axioms ThreeCubesResearch.CoprimeTwistCountIntersection.point_of_strict
#print axioms ThreeCubesResearch.CoprimeTwistCountIntersection.margin
