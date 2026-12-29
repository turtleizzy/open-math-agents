import Dec29StationaryBox

/-! Uniform estimates without a restriction on the valuation of the level. -/
namespace ThreeCubesResearch.Stationary

def Cover (n q H : ℤ) : Prop := ∀ X Y Z : ℤ, ∃ x y z : ℤ,
    n ≡ x^3+y^3+z^3 [ZMOD q] ∧ |x-X| < H ∧ |y-Y| < H ∧ |z-Z| < H

variable {n q H : ℤ}

lemma Cover.neg (h : Cover (-n) q H) : Cover n q H := by
  intro X Y Z
  obtain ⟨x,y,z,he,hx,hy,hz⟩ := h (-X) (-Y) (-Z)
  rw [abs_lt] at hx hy hz
  refine ⟨-x,-y,-z,?_,abs_lt.mpr (by omega),abs_lt.mpr (by omega),
    abs_lt.mpr (by omega)⟩
  convert he.neg using 1 <;> ring

lemma Cover.scale (h : Cover n q H) : Cover (27*n) (9*q) (3*H) := by
  intro X Y Z
  obtain ⟨x,y,z,he,hx,hy,hz⟩ := h (X/3) (Y/3) (Z/3)
  rw [abs_lt] at hx hy hz
  refine ⟨3*x,3*y,3*z,?_,abs_lt.mpr (by omega),abs_lt.mpr (by omega),
    abs_lt.mpr (by omega)⟩
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp he
  exact Int.modEq_iff_dvd.mpr ⟨3*w,by linear_combination 27*hw⟩

lemma shift (hp : 0 < q) (x X : ℤ) : ∃ u : ℤ, x ≡ u [ZMOD q] ∧ |u-X| < q := by
  refine ⟨X+(x-X)%q,Int.modEq_iff_dvd.mpr ⟨-((x-X)/q),?_⟩,?_⟩
  · rw [Int.emod_def]
    ring
  · rw [add_sub_cancel_left,abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact Int.emod_lt_of_pos _ hp

lemma Cover.compress (h : Cover n q H) {K : ℤ} (hp : 0 < q) (hc : q ≤ K) :
    Cover n q K := by
  intro X Y Z
  obtain ⟨x,y,z,he,_⟩ := h 0 0 0
  obtain ⟨a,ha,hx⟩ := shift hp x X
  obtain ⟨b,hb,hy⟩ := shift hp y Y
  obtain ⟨c,hh,hz⟩ := shift hp z Z
  exact ⟨a,b,c,he.trans (((ha.pow 3).add (hb.pow 3)).add (hh.pow 3)),
    hx.trans_le hc,hy.trans_le hc,hz.trans_le hc⟩

lemma seeded {k : ℕ} (h : Seed n) : Cover n (3^(k*2)) (310001*3^k) := by
  let j := max 2 (k/4)
  have hd : (3:ℤ)^(k*2) ∣ 3^(j*8+8) := pow_dvd_pow _ (by unfold j; omega)
  have ha : Cover n (3^(k*2)) (310001*3^(j*4)) := by
    intro X Y Z
    obtain ⟨x,y,z,w,he,_,hx,hy,hz⟩ := box h (le_max_left 2 (k/4)) X Y Z
    have hb : (310000:ℤ)*3^(j*4) < 310001*3^(j*4) := by
      gcongr
      norm_num
    refine ⟨x,y,z,Int.modEq_iff_dvd.mpr (dvd_trans hd ⟨-w,?_⟩),hx.trans_lt hb,
      hy.trans_lt hb,hz.trans_lt hb⟩
    linear_combination -he
  by_cases hk : k < 8
  · apply ha.compress (by positivity)
    rw [pow_mul,pow_two]
    have hb : (3:ℤ)^k ≤ 3^8 := by gcongr; omega
    gcongr
    norm_num at hb
    omega
  intro X Y Z
  obtain ⟨x,y,z,he,hx,hy,hz⟩ := ha X Y Z
  have hb : (310001:ℤ)*3^(j*4) ≤ 310001*3^k := by
    unfold j
    gcongr <;> omega
  exact ⟨x,y,z,he,hx.trans_le hb,hy.trans_le hb,hz.trans_le hb⟩

theorem binary_all (k : ℕ)
    (h : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) :
    Cover n (3^(k*2)) (310001*3^k) := by
  induction k generalizing n with
  | zero =>
    intro X Y Z
    exact ⟨X,Y,Z,by simp [Int.ModEq],by simp⟩
  | succ k ih =>
    rcases select h with a|a|a
    · exact seeded a
    · exact Cover.neg (seeded a)
    obtain ⟨m,hm⟩ := a
    have hb := Cover.scale (ih (n:=9*m) (by omega))
    rw [hm]
    rw [show (243:ℤ)*m = 27*(9*m) by ring, Nat.succ_mul,pow_add,pow_succ (3:ℤ) k]
    convert hb using 1 <;> ring

#print axioms binary_all

end ThreeCubesResearch.Stationary
