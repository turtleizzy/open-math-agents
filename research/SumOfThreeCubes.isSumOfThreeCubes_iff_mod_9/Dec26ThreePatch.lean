import Dec26UnitLift

/-! The prescribed choices at the ramified prime. -/
namespace ThreeCubesResearch.CubicPatch
open TripleReciprocity

variable {n a b x y : ℤ} {p : ℕ}

lemma AtThree.move (h : AtThree n p a b) (hx : x≡a [ZMOD 9]) (hy : y≡b [ZMOD 9]) :
    AtThree n p x y := by
  have he : axis n x y≡axis n a b [ZMOD 9] := by
    unfold axis
    split
    · exact hx.sub hy
    · exact hy
  exact ⟨mt (hx.of_dvd (by decide : (3:ℤ)∣9)).dvd_iff.mp h.1,
    (he.of_dvd (by decide : (3:ℤ)∣9)).dvd_iff.mpr h.2.1,he.dvd_iff.trans h.2.2⟩

lemma AtThree.scale (h : AtThree n p a b) {t : ℤ} (ht : ¬3∣t) :
    AtThree n p (t*a) (t*b) := by
  have e : axis n (t*a) (t*b)=t*axis n a b := by unfold axis;split <;> ring
  have c : IsCoprime (9:ℤ) t := by
    rw [show (9:ℤ)=3^2 from rfl]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr ht).pow_left
  unfold AtThree
  rw [e]
  refine ⟨fun d => h.1 ((Int.prime_three.dvd_or_dvd d).resolve_left ht),
    dvd_mul_of_dvd_right h.2.1 _,?_⟩
  exact ⟨fun d => h.2.2.mp (c.dvd_of_dvd_mul_left d),fun ne => dvd_mul_of_dvd_right (h.2.2.mpr ne) _⟩

lemma cube_nine {u : ℤ} (h : u^2=1) (j : ℤ) :
    (u+3*j)^3 ≡ u^3+9*j [ZMOD 27] := by
  exact Int.modEq_iff_dvd.mpr ⟨-(u+j)*j^2,by linear_combination -9*j*h⟩

lemma three_seed (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (p : ℕ) :
    ∃ a b z : ℤ, AtThree n p a b ∧ 27∣a^3+b^3+z^3-n := by
  have hint : n%9≠4 ∧ n%9≠5 := by unfold Int.ModEq at hn;omega
  have start : ∃ u z : ℤ, u^2=1 ∧
      9∣n-((if Hard n then 2 else 1)*u^3+z^3) := by
    by_cases hd : Hard n
    · rw [if_pos hd]
      rcases hd with h|h
      · exact ⟨1,1,by decide,by norm_num;omega⟩
      · exact ⟨-1,-1,by decide,by norm_num;omega⟩
    rw [if_neg hd]
    unfold Hard at hd
    have : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=7 ∨ n%9=8 := by omega
    rcases this with h|h|h|h|h
    · exact ⟨1,-1,by decide,by norm_num;omega⟩
    · exact ⟨1,0,by decide,by norm_num;omega⟩
    · exact ⟨1,1,by decide,by norm_num;omega⟩
    · exact ⟨-1,-1,by decide,by norm_num;omega⟩
    · exact ⟨-1,0,by decide,by norm_num;omega⟩
  obtain ⟨u,z,hu,j,hj⟩ := start
  have h0 : ¬3∣u := fun d => Int.prime_three.not_dvd_one (hu ▸ dvd_pow d (by decide : (2:ℕ)≠0))
  let i : ℤ := if p=3 then 1 else 0
  have ic : (9:ℤ)∣3*i ↔ p≠3 := by unfold i;split <;> omega
  by_cases hd : Hard n
  · rw [if_pos hd] at hj
    refine ⟨u+3*(i-j),u+3*(2*i-j),z,⟨by omega,?_,?_⟩,?_⟩
    · rw [axis,if_pos hd];omega
    · rw [axis,if_pos hd];omega
    have h1 := (cube_nine hu (i-j)).add (cube_nine hu (2*i-j))
    have h2 := Int.modEq_iff_dvd.mp h1
    omega
  · rw [if_neg hd] at hj
    refine ⟨u+3*j,3*i,z,⟨by omega,?_,?_⟩,?_⟩
    · rw [axis,if_neg hd];exact dvd_mul_right _ _
    · rw [axis,if_neg hd];exact ic
    have h1 := Int.modEq_iff_dvd.mp (cube_nine hu j)
    have h2 : (27:ℤ)∣(3*i)^3 := by rw [mul_pow];exact dvd_mul_right _ _
    omega

theorem three_precision (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (p k : ℕ) :
    ∃ a b z : ℤ, AtThree n p a b ∧ a^3+b^3+z^3 ≡ n [ZMOD (3:ℤ)^k] := by
  obtain ⟨a,b,z,h,he⟩ := three_seed hn p
  obtain ⟨x,hx,hd⟩ := cube_precision (d:=1) (s:=1) (n:=n-b^3-z^3)
    Nat.prime_three (by decide) (by decide) h.1 (by change 27∣_;omega) k
  refine ⟨x,b,z,h.move hx (Int.ModEq.refl _),?_⟩
  have hv : (3:ℤ)^k∣x^3-(n-b^3-z^3) := dvd_trans (pow_dvd_pow 3 (by omega)) hd
  exact Int.modEq_iff_dvd.mpr (by rw [show n-(x^3+b^3+z^3)= -(x^3-(n-b^3-z^3)) by ring];exact dvd_neg.mpr hv)

#print axioms three_precision
end ThreeCubesResearch.CubicPatch
