import Dec29ICNHallHensel

/-! Primitive triples in simultaneous congruences, given one nonsingular starting residue. -/
namespace ThreeCubesResearch.ICN.Hall.Hom

private theorem combine (m n u v : ℤ) (cp : IsCoprime m n) :
    ∃ b : ℤ, m ∣ b-u ∧ n ∣ b-v := by
  obtain ⟨i,j,h⟩ := cp
  exact ⟨u+(v-u)*i*m,⟨(v-u)*i,by ring⟩,(u-v)*j,by linear_combination (v-u)*h⟩

private theorem bounded (a P t : ℤ) (ha : a ≠ 0) (hp : 0 < P)
    (cp : IsCoprime a P) :
    ∃ b : ℤ, |a| *P ≤ b ∧ b < 2*(|a| *P) ∧ P ∣ b-t ∧ IsCoprime a b := by
  obtain ⟨y,ht,hy⟩ := combine P a t 1 cp.symm
  let B := |a| *P
  have hB : 0 < B := mul_pos (abs_pos.mpr ha) hp
  let b := y%B+B
  have h : B ∣ b-y := by
    exact ⟨1-y/B,by unfold b; linear_combination Int.emod_add_mul_ediv y B⟩
  have d : P ∣ b-t := by
    have e := dvd_trans (show P ∣ B from dvd_mul_left _ _) h
    simpa using dvd_add e ht
  have v : a ∣ b-1 := by
    have e := dvd_trans (show a ∣ B from dvd_mul_of_dvd_left (by simp) _) h
    simpa using dvd_add e hy
  obtain ⟨i,hi⟩ := v
  refine ⟨b, ?_, ?_, d, -i,1,by linear_combination hi⟩
  · exact le_add_of_nonneg_left (Int.emod_nonneg _ hB.ne')
  · have l := Int.emod_lt_of_pos y hB
    change y%B+B < 2*B
    omega

structure Start (a u M n : ℤ) : Prop where
  one : 3 ∣ a-1
  odd : IsCoprime a 2
  modulus : 0 < M
  atM : IsCoprime a M
  away : IsCoprime (3:ℤ) M
  value : M ∣ n-L a u
  simple : IsCoprime (slope a u) M

def period (M : ℤ) (k : ℕ) := (3:ℤ)^(k+1)*M^k

theorem choose {a u M n : ℤ} (h : Start a u M n) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ b : ℤ, |a| *period M k ≤ b ∧ b < 2*(|a| *period M k) ∧ IsCoprime a (2*b) ∧
      (3:ℤ)^(k+2)*M^k ∣ n - L a b := by
  have ha : a ≠ 0 := by have := h.one; omega
  have c3 : IsCoprime a 3 := by
    obtain ⟨w,hw⟩ := h.one
    exact ⟨1,-w,by linear_combination hw⟩
  obtain ⟨s,hs⟩ := at_three a n h.one hn k
  obtain ⟨r,_,hr⟩ := hensel a u n M h.value h.simple k
  have cp : IsCoprime ((3:ℤ)^(k+1)) (M^k) := h.away.pow_left.pow_right
  obtain ⟨t,ts,tr⟩ := combine _ _ s r cp
  have mp : 0 < period M k := by have := h.modulus; unfold period; positivity
  have cc : IsCoprime a (period M k) := c3.pow_right.mul_right h.atM.pow_right
  obtain ⟨b,hb,lb,bt,ab⟩ := bounded a _ t ha mp cc
  have bs : (3:ℤ)^(k+1) ∣ b-s := by
    have e := dvd_trans (show (3:ℤ)^(k+1) ∣ period M k from dvd_mul_right _ _) bt
    simpa using dvd_add e ts
  have br : M^k ∣ b-r := by
    have e := dvd_trans (show M^k ∣ period M k from dvd_mul_left _ _) bt
    simpa using dvd_add e tr
  have cop : IsCoprime ((3:ℤ)^(k+2)) (M^k) := h.away.pow_left.pow_right
  refine ⟨b,hb,lb,h.odd.mul_right ab,cop.mul_dvd ?_ ?_⟩
  · simpa using dvd_sub hs (compatible_three a s b k bs)
  simpa using dvd_sub (dvd_trans (pow_dvd_pow M (show k ≤ k+1 by omega)) hr)
    (compatible a r b _ br)

theorem witnesses {a u M n : ℤ} (h : Start a u M n) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ b x y z : ℤ, |a| *period M k ≤ b ∧ b < 2*(|a| *period M k) ∧
      (∀ m : ℤ, m ∣ x → m ∣ y → m ∣ z → m ∣ 1) ∧
      x^3+y^3+z^3=L a b ∧ (3:ℤ)^(k+2)*M^k ∣ n-(x^3+y^3+z^3) := by
  obtain ⟨b,hb,lb,c,d⟩ := choose h hn k
  refine ⟨b,X a b,Y a b,Z a b,hb,lb,fun m => primitive h.one c, exact_level h.one b,?_⟩
  rwa [exact_level h.one b]

#print axioms choose
#print axioms witnesses
end ThreeCubesResearch.ICN.Hall.Hom
