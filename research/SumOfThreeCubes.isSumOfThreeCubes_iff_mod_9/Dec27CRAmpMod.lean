import Dec27CRAmp

/-! All admissible residue classes at powers of three on the amplified conic. -/

namespace ThreeCubesResearch.CubicReturn.Amp

namespace Parameter

def a (w : ℤ) := 1 - 108*w^2
def b (w : ℤ) := 1 + 360*w^2 - 3888*w^4
def j (h w : ℤ) := a w + 3*h^2
def l (w : ℤ) := 2*(a w)^2 + 18*a w - 27
def d (h w : ℤ) := a w - 3*h^2 - 6*h - 36*w*(1+h)

def intercept (h w : ℤ) := 8*(j h w)^5*a w*b w*j h w
def slope (h w : ℤ) := 8*(j h w)^5*l w*(a w+3)*d h w
def f (h w : ℤ) := intercept h w + slope h w*w

theorem value (h r : ℤ) : level r (J r h) (U r h) = f h (r^3) := by
  have hu : r^2*U r h = d h (r^3)*r^3 := by
    unfold U N J A d a
    ring
  have hj : J r h = j h (r^3) := by unfold J j A a; ring
  have ha : A r = a (r^3) := by unfold A a; ring
  have hb : H r = b (r^3) := by unfold H b; ring
  have hl : L r = l (r^3) := by unfold L l; rw [ha]
  unfold level f intercept slope
  rw [mul_assoc (L r * (A r + 3)), hu, hj, hb, hl, ha]
  ring

private theorem lift_three {x y t : ℤ} (h : x ≡ y [ZMOD t]) (c : ℤ) (hc : 3 ∣ c) :
    c*x ≡ c*y [ZMOD 3*t] :=
  (h.mul_left' (c := c)).of_dvd (mul_dvd_mul_right hc t)

theorem slope_mod (h w : ℤ) : slope h w ≡ 1 [ZMOD 3] := by
  have ha : a w ≡ 1 [ZMOD 3] :=
    Int.modEq_iff_dvd.mpr ⟨36*w^2, by unfold a; ring⟩
  have hj : j h w ≡ 1 [ZMOD 3] :=
    (Int.modEq_iff_dvd.mpr ⟨-h^2, by unfold j; ring⟩ : j h w ≡ a w [ZMOD 3]).trans ha
  have hd : d h w ≡ 1 [ZMOD 3] :=
    (Int.modEq_iff_dvd.mpr ⟨h^2+2*h+12*w*(1+h), by unfold d; ring⟩ :
      d h w ≡ a w [ZMOD 3]).trans ha
  have hl : l w ≡ 2*1^2+18*1-27 [ZMOD 3] :=
    (((ha.pow 2).mul_left 2).add (ha.mul_left 18)).sub (.refl 27)
  exact (((((hj.pow 5).mul_left 8).mul hl).mul (ha.add (.refl 3))).mul hd).trans
    (by decide)

theorem increment (h w t : ℤ) : f h w + t ≡ f h (w+t) [ZMOD 3*t] := by
  have hw : w ≡ w+t [ZMOD t] := Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  have ha : a w ≡ a (w+t) [ZMOD 3*t] :=
    (Int.ModEq.refl 1).sub (lift_three (hw.pow 2) 108 (by decide))
  have hb : b w ≡ b (w+t) [ZMOD 3*t] :=
    ((Int.ModEq.refl 1).add (lift_three (hw.pow 2) 360 (by decide))).sub
      (lift_three (hw.pow 4) 3888 (by decide))
  have hj : j h w ≡ j h (w+t) [ZMOD 3*t] := ha.add (.refl _)
  have hl : l w ≡ l (w+t) [ZMOD 3*t] :=
    (((ha.pow 2).mul_left 2).add (ha.mul_left 18)).sub (.refl 27)
  have hd : d h w ≡ d h (w+t) [ZMOD 3*t] :=
    ((ha.sub (.refl _)).sub (.refl _)).sub
      ((lift_three hw 36 (by decide)).mul_right _)
  have hi : intercept h w ≡ intercept h (w+t) [ZMOD 3*t] :=
    ((((hj.pow 5).mul_left 8).mul ha).mul hb).mul hj
  have hs : slope h w ≡ slope h (w+t) [ZMOD 3*t] :=
    ((((hj.pow 5).mul_left 8).mul hl).mul (ha.add (.refl 3))).mul hd
  have ht : t ≡ slope h (w+t)*t [ZMOD 3*t] := by
    simpa only [one_mul] using (slope_mod h (w+t)).symm.mul_right' (c := t)
  unfold f
  rw [mul_add, ← add_assoc]
  exact (hi.add (hs.mul_right w)).add ht

theorem first (n : ℤ) (ha : n % 9 ≠ 4) (hb : n % 9 ≠ 5) :
    ∃ r h : ℤ, (r=1 ∨ r=2) ∧ (f h (r^3) ≡ n [ZMOD 9] ∨ f h (r^3) ≡ -n [ZMOD 9]) := by
  have h₀ : f 0 (1^3) % 9 = 0 := by decide
  have h₁ : f 1 (1^3) % 9 = 6 := by decide
  have h₂ : f 0 (2^3) % 9 = 7 := by decide
  have h₃ : f 1 (2^3) % 9 = 1 := by decide
  by_cases z : n%9=0
  · exact ⟨1,0,Or.inl rfl,Or.inl (h₀.trans z.symm)⟩
  by_cases e : n%9=3 ∨ n%9=6
  · exact ⟨1,1,Or.inl rfl,by unfold Int.ModEq; omega⟩
  by_cases g : n%9=2 ∨ n%9=7
  · exact ⟨2,0,Or.inr rfl,by unfold Int.ModEq; omega⟩
  exact ⟨2,1,Or.inr rfl,by unfold Int.ModEq; omega⟩

theorem power (k : ℕ) (r h n : ℤ) (hr : r=1 ∨ r=2)
    (hn : f h (r^3) ≡ n [ZMOD 9]) :
    ∃ u : ℤ, u ≠ 0 ∧ level u (J u h) (U u h) ≡ n [ZMOD 3^k] := by
  let g (x : ℤ) := f h (r^3+9*x)-n
  have zero : (9:ℤ) ∣ g 0 := by simpa [g] using hn.symm.dvd
  have inc (x y : ℤ) : ∃ q : ℤ, g (x+y)=g x+9*y*(1+3*q) := by
    obtain ⟨q,hq⟩ := (increment h (r^3+9*x) (9*y)).dvd
    refine ⟨q, ?_⟩
    unfold g
    rw [show r^3+9*(x+y)=r^3+9*x+9*y by ring]
    linear_combination hq
  obtain ⟨x,hx⟩ := Line.affine_lift 3 9 1 g (by decide) zero inc (k+1)
  have non : ¬(3:ℤ) ∣ 1*r^2 := by rcases hr with rfl|rfl <;> decide
  obtain ⟨u,hu⟩ := Line.cube_three 1 (r^3+9*x) r non ⟨-x,by ring⟩ (k+1)
  rw [one_mul, pow_succ] at hu
  have h3 : (3:ℤ) ∣ u^3-(r^3+9*x) := dvd_trans (dvd_mul_left _ _) hu
  have un : u ≠ 0 := by
    intro hz
    rcases hr with rfl|rfl <;> rw [hz] at h3 <;> norm_num at h3 <;> omega
  refine ⟨u,un,?_⟩
  rw [value]
  have step := increment h (r^3+9*x) (u^3-(r^3+9*x))
  rw [add_sub_cancel] at step
  have hk : (3:ℤ)^k ∣ u^3-(r^3+9*x) := dvd_trans (dvd_mul_right _ _) hu
  have he := step.of_dvd (dvd_mul_of_dvd_right hk 3)
  have hy : (3:ℤ)^k ∣ g x := by
    apply dvd_trans _ hx
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_succ k)) 9
  apply Int.ModEq.symm
  exact (Int.modEq_iff_dvd.mpr (show (3:ℤ)^k ∣
    f h (r^3+9*x) + (u^3-(r^3+9*x)) - n by
      rw [add_sub_right_comm]
      exact dvd_add hy hk)).trans he

theorem supply (n : ℤ) (ha : n % 9 ≠ 4) (hb : n % 9 ≠ 5) (k : ℕ) :
    ∃ r h : ℤ, r ≠ 0 ∧
      (level r (J r h) (U r h) ≡ n [ZMOD 3^k] ∨
       level r (J r h) (U r h) ≡ -n [ZMOD 3^k]) := by
  obtain ⟨r,h,hr,e|e⟩ := first n ha hb
  · obtain ⟨u,hu,eq⟩ := power k r h n hr e
    exact ⟨u,h,hu,Or.inl eq⟩
  · obtain ⟨u,hu,eq⟩ := power k r h (-n) hr e
    exact ⟨u,h,hu,Or.inr eq⟩

#print axioms supply

end Parameter

end ThreeCubesResearch.CubicReturn.Amp
