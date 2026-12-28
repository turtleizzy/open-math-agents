import Dec27GESmallNorm

/-! In a uniform range around zero every positive norm in ℤ[∛(a³-1)]
is a cube. The level 57 supplies a concrete obstruction for mixed planes. -/

namespace ThreeCubesResearch.Dec27GE.Small

theorem pos {a m t x y z : ℝ} (h : N a x y z=m) (hm : 0<m)
    (ht : t^3=a^3-1) : 0<A t x y z := by
  have e := norm a t x y z ht
  rw [h] at e
  by_contra! ha
  have hq : 0≤(B t x y z)^2+3*(L t y z)^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  linarith [mul_nonpos_of_nonpos_of_nonneg ha hq]

theorem arch {a m t x y z : ℝ} (h : N a x y z=m) (ha : 5≤a)
    (hm : 0<m) (hm' : m≤3*(a-4)*(a-2))
    (ht : t^3=a^3-1) (hl : a-1<t)
    (h₁ : a-4≤a*A t x y z) (h₂ : A t x y z<3*a*(a-4)) :
    |z|<1 ∧ (z=0 → |y|<2) := by
  let Q := (B t x y z)^2+3*(L t y z)^2
  have e : 4*m=A t x y z*Q := h ▸ norm a t x y z ht
  have hq : 0≤Q := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hq' : Q≤12*(a-2)*a := by
    apply le_of_mul_le_mul_left _ (show 0<a-4 by linarith)
    linarith [mul_le_mul_of_nonneg_right h₁ hq,
      mul_le_mul_of_nonneg_right hm' (show 0≤a by linarith),
      congrArg (fun w => a*w) e]
  dsimp only [Q] at hq'
  have hb : |B t x y z|<4*(a-1) := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (L t y z), sq_nonneg (a-1)]
  have hd : |L t y z|<2*(a-1) := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (B t x y z)]
  have he : 2*A t x y z-B t x y z-3*L t y z=6*t^2*z := by
    unfold A B L
    ring
  have hp := pos h hm ht
  rw [abs_lt] at hb hd
  constructor
  · have ht₂ : (a-1)^2<t^2 := by nlinarith
    rw [abs_lt]
    constructor
    · by_contra! bad
      linarith [mul_le_mul_of_nonneg_left bad (sq_nonneg t)]
    · by_contra! bad
      linarith [mul_le_mul_of_nonneg_left bad (sq_nonneg t)]
  · rintro rfl
    unfold L at hd
    rw [abs_lt]
    constructor <;> nlinarith

theorem binary (a m x y : ℤ) (h : N a x y 0=m) (ha : 5≤a)
    (hm : 0<m) (hm' : m≤3*(a-4)*(a-2)) (hy : |y|<2) :
    ∃ u : ℤ, m=u^3 := by
  have mono : StrictMono (fun a : ℤ => a^3) := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow
  rw [abs_lt] at hy
  have cases : y=0 ∨ y=1 ∨ y= -1 := by omega
  rcases cases with rfl|rfl|rfl <;> unfold N at h
  · exact ⟨x,by linear_combination -h⟩
  · have hx : -a<x := mono.lt_iff_lt.mp (by nlinarith)
    have hx' : x< -a+1 := mono.lt_iff_lt.mp (by nlinarith)
    omega
  · have hx : x<a+1 := mono.lt_iff_lt.mp (by nlinarith)
    have hx' : a≤x := mono.le_iff_le.mp (by nlinarith)
    have : x=a := by omega
    subst x
    exact ⟨1,by linear_combination -h⟩

theorem cast {a m x y z : ℤ} (h : N a x y z=m) :
    N (a:ℝ) (x:ℝ) (y:ℝ) (z:ℝ)=(m:ℝ) := by
  unfold N at *
  exact_mod_cast h

theorem small {a m x y z : ℤ} (h : N a x y z=m) (ha : 5≤a)
    (hm : 0<m) (hm' : m≤3*(a-4)*(a-2)) : ∃ u : ℤ, m=u^3 := by
  have ha' : 5≤(a:ℝ) := by exact_mod_cast ha
  have hm₁ : 0<(m:ℝ) := by exact_mod_cast hm
  have hm₂ : (m:ℝ)≤3*((a:ℝ)-4)*((a:ℝ)-2) := by exact_mod_cast hm'
  obtain ⟨t,hl,hh,ht⟩ := root a ha'
  have hv : Value a m t (A t x y z) := ⟨x,y,z,h,rfl⟩
  obtain ⟨u,v,w,hN,h₁,h₂⟩ := balance ht ha' hl hh (pos (cast h) hm₁ ht) hv
  obtain ⟨hw,hv'⟩ := arch (cast hN) ha' hm₁ hm₂ ht hl h₁ h₂
  have hw' : |w|<1 := by exact_mod_cast hw
  rw [abs_lt] at hw'
  have hw₀ : w=0 := by omega
  subst w
  have hv₂ := hv' (by simp)
  exact binary a m u v hN ha hm hm' (by exact_mod_cast hv₂)

theorem obstruction (x y z : ℤ) :
    x^3+3511807*y^3+3511807^2*z^3-3*3511807*x*y*z≠57 := by
  intro h
  have hN : N 152 x y z=57 := by unfold N; linear_combination h
  obtain ⟨u,hu⟩ := small hN (by decide) (by decide) (by decide)
  have mono : StrictMono (fun a : ℤ => a^3) :=
    (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow
  have hl : 3<u := mono.lt_iff_lt.mp (by linarith)
  have hh : u<4 := mono.lt_iff_lt.mp (by linarith)
  omega

theorem sample :
    ((152:ℤ)^3+(-1)^3=3511807) ∧ 3511807=13*151*1789 ∧
    ((134:ℤ)^3+3511807=57*47^3) ∧ (4:ℤ)^3+1^3+(-2)^3=57 := by decide

#print axioms pos
#print axioms arch
#print axioms binary
#print axioms cast
#print axioms small
#print axioms obstruction
#print axioms sample
end ThreeCubesResearch.Dec27GE.Small
